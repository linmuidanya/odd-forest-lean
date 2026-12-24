import EvenForest.Lower

/-!
# Odd paths and their two extremal colourings

We use Duo-Lei Wang's concrete model of undirected edges, forests and
colourings in `even-forest-lean`. Orders count vertices. The anti-Ramsey
number is the *maximum avoiding* count, not the forcing threshold.
The two lower constructions are those of Fang–Győri–Lu–Xiao, Proposition 1.
-/

namespace OddForest
open EvenForest Classical
noncomputable section

def OddOrders (F : List Nat) : Prop := ∀ k ∈ F, 3 ≤ k ∧ k % 2 = 1
def IsOddLinearForest (F : List Nat) : Prop := 2 ≤ F.length ∧ OddOrders F
def hubs (F : List Nat) : Nat := (F.sum - F.length) / 2 - 1
def cover (b n : Nat) : Nat := b*n - chooseTwo (b+1)
def target (F : List Nat) (n : Nat) : Nat :=
  max (chooseTwo (F.sum-2)) (cover (hubs F) n) + 1
def forcing (F : List Nat) (n : Nat) : Nat := target F n + 1

/-- Exact statement of Theorem 1.1. -/
def Classification : Prop :=
  ∀ (n : Nat) (F : List Nat), IsOddLinearForest F → F.sum ≤ n →
    antiRamsey n F = target F n

variable {n b : Nat} {F : List Nat}

theorem OddOrders.cons {k : Nat} :
    OddOrders (k :: F) ↔ (3 ≤ k ∧ k % 2 = 1) ∧ OddOrders F := by
  simp [OddOrders]

theorem OddOrders.order (h : OddOrders F) : 3*F.length ≤ F.sum :=
  sumLower (fun k hk => (h k hk).1)

theorem OddOrders.parity (h : OddOrders F) :
    F.sum = 2*((F.sum-F.length)/2) + F.length := by
  induction F with
  | nil => rfl
  | cons k F ih =>
    obtain ⟨⟨hk,hk'⟩,hf⟩ := OddOrders.cons.mp h
    have := ih hf
    simp only [List.sum_cons,List.length_cons]
    omega

theorem IsOddLinearForest.order (h : IsOddLinearForest F) :
    F.sum = 2*hubs F + F.length + 2 := by
  have := h.2.order
  have := h.2.parity
  have := h.1
  unfold hubs
  omega

theorem IsOddLinearForest.minHubs (h : IsOddLinearForest F) :
    F.length ≤ hubs F + 1 := by
  have := h.order
  have := h.2.order
  omega

theorem IsOddLinearForest.pos (h : IsOddLinearForest F) : 1 ≤ hubs F := by
  have := h.1
  have := h.minHubs
  omega

theorem cover_count (h : b ≤ n) :
    cover b n + chooseTwo (b+1) = b*n := by
  obtain ⟨S,hS⟩ := getSet b h
  have hs := meetingCount S
  rw [hS] at hs
  unfold cover
  omega

theorem odd_clique (hf : IsOddLinearForest F) (hn : F.sum ≤ n) :
    ∃ c : Coloring n, UsesColors c = chooseTwo (F.sum-2) + 1 ∧ avoids c F := by
  obtain ⟨S,hS⟩ := getSet (n := n) (F.sum-2) (by omega)
  have := hf.order
  refine ⟨cliqueColor S,?_,cliqueAvoid S 3 (.inr rfl) (fun k hk => (hf.2 k hk).1) (by omega)⟩
  rw [cliquePalette (by omega),hS]

/-- Counting a path's edges by the incidences with the cover. If its first
vertex is covered one further incidence is available at that end. -/
theorem pathCharge (S : VSet n) (p : WalkList n) (hp : p.Nodup)
    (hr : ((pathEdges p).map (linearColor S)).Nodup) :
    p.length + hits S (p.take 1) ≤
      1 + 2*hits S p + mark ((pathEdges p).map (linearColor S)) := by
  induction p with
  | nil => simp [hits]
  | cons x p ih =>
    cases p with
    | nil => by_cases hx : S x <;> simp [hits,hx] <;> omega
    | cons y ys =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp hp
      rw [pathEdges,List.map_append] at hr ⊢
      have hi := ih ht (List.nodup_append.mp hr).2.1
      rw [markAdd hr]
      have hc : hits S (x::y::ys) = hits S [x] + hits S (y::ys) := hitsAppend S [x] _
      have hpay : 1 ≤ hits S [x] + hits S [y] +
          mark ((edgeBetween x y).map (linearColor S)) := by
        by_cases hx' : S x
        · simp [hits,hx'] <;> omega
        by_cases hy : S y
        · simp [hits,hy] <;> omega
        obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (fun h => hx (by simp [h]))
        have hv := pairVertices (e := e) (x := x) (y := y) (by simp [he])
        have hm : ¬ meets S e := by unfold meets; grind
        simp [he,linearColor,hm,mark]
      rw [hc]
      simp only [List.take_succ_cons,List.take_zero,List.length_cons] at hi ⊢
      omega

theorem forestCharge (S : VSet n) (ps : List (WalkList n)) (hp : ps.flatten.Nodup)
    (hr : ((ps.flatMap pathEdges).map (linearColor S)).Nodup) :
    ps.flatten.length ≤ ps.length + 2*hits S ps.flatten +
      mark ((ps.flatMap pathEdges).map (linearColor S)) := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [List.flatten_cons,List.nodup_append] at hp
    rw [List.flatMap_cons,List.map_append] at hr
    have h := List.nodup_append.mp hr
    have ha := pathCharge S p hp.1 h.1
    have hb := ih hp.2.1 h.2.1
    rw [List.flatten_cons,List.length_append,List.length_cons,hitsAppend,
      List.flatMap_cons,List.map_append,markAdd hr]
    omega

theorem odd_linear (hf : IsOddLinearForest F) (hn : F.sum ≤ n) :
    ∃ c : Coloring n, UsesColors c = cover (hubs F) n + 1 ∧ avoids c F := by
  have horder := hf.order
  obtain ⟨S,hS⟩ := getSet (n := n) (hubs F) (by omega)
  refine ⟨linearColor S,?_,?_⟩
  · obtain ⟨e,he⟩ := outsidePair (S := S) (by omega)
    rw [patternPalette (c := linearColor S) (G := meets S) (fun _ => rfl)
        ⟨e,fun h => h.elim he.1 he.2⟩]
    have hs := meetingCount S
    rw [hS] at hs
    unfold cover
    omega
  · rintro ⟨ps,⟨hl,hd⟩,hr⟩
    have ha := forestCharge S ps hd hr
    have hb := hitsBound hd S
    have hc := markAtMost ((ps.flatMap pathEdges).map (linearColor S))
    have he := congrArg List.length hl
    rw [List.length_map] at he
    rw [List.length_flatten,hl] at ha
    omega

theorem attained (hf : IsOddLinearForest F) (hn : F.sum ≤ n) :
    ∃ c : Coloring n, UsesColors c = target F n ∧ avoids c F := by
  unfold target
  rcases Nat.le_total (cover (hubs F) n) (chooseTwo (F.sum-2)) with h|h
  · rw [Nat.max_eq_left h]
    exact odd_clique hf hn
  rw [Nat.max_eq_right h]
  exact odd_linear hf hn

theorem lower (hf : IsOddLinearForest F) (hn : F.sum ≤ n) :
    target F n ≤ antiRamsey n F := by
  obtain ⟨c,he,hc⟩ := attained hf hn
  rw [← he]
  exact arWitness hc

theorem exact_iff (hf : IsOddLinearForest F) (hn : F.sum ≤ n) :
    antiRamsey n F = target F n ↔
    ∀ c : Coloring n, UsesColors c = forcing F n → HasRainbowCopy c F := by
  unfold forcing
  rw [← threshold]
  exact ⟨Nat.le_of_eq,fun h => Nat.le_antisymm h (lower hf hn)⟩

end
end OddForest
