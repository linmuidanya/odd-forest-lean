import OddForest.Basic
import EvenForest.Main
/-!
# General upper bounds from joined paths

We use the kernel-checked even path theorem (Yuan) and the two-path
classification in Wang's public even-forest project. The two arguments
have different linear branches, and hence different applicability.
-/
namespace OddForest
open EvenForest
variable {n m : Nat} {F : List Nat}

theorem cutAll (F : List Nat) : contained F [F.sum] := by
  intro N ps hp
  obtain ⟨p,rfl,hp'⟩ := List.map_eq_singleton_iff.mp hp.1
  obtain ⟨qs,hq,hf,hg⟩ := cutPath F p hp'
  refine ⟨qs,⟨hq,by simpa [hf] using hp.2⟩,?_⟩
  intro e he
  exact List.mem_flatMap.mpr ⟨p,by simp,hg e he⟩

theorem singleEvenUpper (hf : IsOddLinearForest F) (hs : F.sum = 2*m)
    (hn : F.sum ≤ n) : antiRamsey n F ≤ max (C m) (L m n+1) := by
  have := hf.1
  have := hf.2.order
  rw [← yuanEvenPath (by omega : 3 ≤ m) (by omega : 2*m ≤ n), ← hs]
  exact monotoneAR (cutAll F) (by simp [hn])

theorem splitEvenUpper (hf : IsOddLinearForest F) (hs : F.sum = 2*m)
    (hn : F.sum ≤ n) (hq : 4 ≤ F.length) :
    antiRamsey n F ≤ max (C m) (L m n) := by
  match F with
  | [] | [_] => simp at hq
  | x::y::R =>
    obtain ⟨⟨hx,hx'⟩,h'⟩ := OddOrders.cons.mp hf.2
    obtain ⟨⟨hy,hy'⟩,hR⟩ := OddOrders.cons.mp h'
    have hr := hR.order
    simp only [List.length_cons,List.sum_cons] at hq hs hn
    let a := (x+y)/2
    let b := R.sum/2
    have ha : x+y=2*a := by unfold a;omega
    have hb : R.sum=2*b := by unfold b;omega
    rw [← twoPaths (by omega : 2 ≤ a) (by omega : 2 ≤ b)
      (by omega : a+b=m) (by omega : 2*m ≤ n)]
    have h : contained (x::y::R) [[x,y].sum,R.sum] :=
      cutPair (U:=[x,y]) (V:=R) (.refl _)
    rw [show [x,y].sum = 2*a by simp [ha],hb] at h
    exact monotoneAR (F:=[2*a,2*b]) h (by simp;omega)

/-- The complete initial clique interval from the even-path bound. This
also covers the two-triple order m=3 on its strict clique side. -/
theorem early_even (hf : IsOddLinearForest F) (hs : F.sum = 2*m)
    (hn : F.sum ≤ n) (he : L m n < C m) :
    antiRamsey n F = target F n := by
  have hu := singleEvenUpper hf hs hn
  have hcl : C m ≤ target F n := by unfold C target;rw [hs];omega
  exact Nat.le_antisymm (by omega) (lower hf hn)

/-- At least four components allow equality of the two even-forest
branches as well. The conclusion concerns the original odd orders. -/
theorem early_even_closed (hf : IsOddLinearForest F) (hs : F.sum = 2*m)
    (hn : F.sum ≤ n) (hq : 4 ≤ F.length) (he : L m n ≤ C m) :
    antiRamsey n F = target F n := by
  have hu := splitEvenUpper hf hs hn hq
  have hcl : C m ≤ target F n := by unfold C target;rw [hs];omega
  exact Nat.le_antisymm (by omega) (lower hf hn)

theorem evenPrefix (hf : IsOddLinearForest F) (hn : F.sum ≤ n)
    (he : F.length % 2 = 0) (hd : 4*n ≤ 5*F.sum-6) :
    antiRamsey n F = target F n := by
  have hs := hf.order
  have hq := hf.1
  have ht := hf.2.order
  let m := F.sum/2
  have h : F.sum = 2*m := by unfold m;omega
  by_cases hm : 4 ≤ m
  · apply early_even hf h hn
    have hy := crossover hm (by omega : 2*m ≤ n)
    unfold pairStart at hy
    omega
  have hm3 : m = 3 := by omega
  apply early_even hf h hn
  rw [hm3]
  have hn6 : n = 6 := by omega
  rw [hn6]
  decide

theorem twoOrders_bounds (hf : IsOddLinearForest F) (hq : F.length = 2)
    (hn : F.sum ≤ n) :
    target F n ≤ antiRamsey n F ∧ antiRamsey n F ≤ target F n + 1 := by
  have h := hf.order
  have hs : F.sum = 2*(hubs F+2) := by omega
  have hu := singleEvenUpper hf hs hn
  have hb := cover_count (by omega : hubs F ≤ n)
  have hc : C (hubs F+2) = chooseTwo (F.sum-2)+1 := by unfold C; rw [hs]
  have hl : L (hubs F+2) n = cover (hubs F) n + 1 := by
    unfold L
    rw [show hubs F+2-2=hubs F by omega,show hubs F+2-1=hubs F+1 by omega]
    omega
  rw [hc,hl] at hu
  exact ⟨lower hf hn,by unfold target;omega⟩

end OddForest
