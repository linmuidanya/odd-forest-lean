import OddForest.Branches
/-!
# Circumference range

This includes Lemma 2.1 and a useful extension to at least five triples.
The graph bounds used here are the verified `egCycle` and
`kopylovCycle` of the upstream project.
-/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n b q v l k S : Nat} {F : List Nat} {c : Coloring n}
  {G : Graph n} {P : WalkList n} {B : VSet n}

theorem has_long_bound (hf : IsOddLinearForest F) (hl : ∃ x ∈ F, 3 < x) :
    F.length ≤ hubs F := by
  have hs := hf.order
  obtain ⟨x,hx,hh⟩ := hl
  obtain ⟨U,V,h⟩ := List.mem_iff_append.mp hx
  have h1 := sumLower (F:=U) (k:=3) fun i hi => (hf.2 i (by rw [h];simp [hi])).1
  have h2 := sumLower (F:=V) (k:=3) fun i hi => (hf.2 i (by rw [h];simp [hi])).1
  have hz : 3*F.length < F.sum := by
    rw [h,List.length_append,List.length_cons,List.sum_append,List.sum_cons]
    omega
  omega

theorem dense_cycle_exists (h : n-1 < size G) (hn : 0 < n) :
    ∃ P, longestCycle G (allV n) P := by
  have hex : ∃ P, cycleOn G (allV n) P := by
    apply Classical.byContradiction
    intro hx
    have hbound := egCycleBound (G:=G) (S:=allV n) (k:=2) (by decide)
      (by rw [cardAll]; omega) (fun Q hQ => False.elim (hx ⟨Q,hQ⟩))
    rw [countAllEdges,cardAll] at hbound
    omega
  obtain ⟨Q,hq⟩ := hex
  obtain ⟨k,⟨P,hp,rfl⟩,hmax⟩ := attain
    (fun k => ∃ P, cycleOn G (allV n) P ∧ P.length = k) n ⟨_,Q,hq,rfl⟩ (by
      rintro _ ⟨R,hR,rfl⟩
      rw [←cardList hR.2.1]
      exact cardLe _)
  exact ⟨P,hp,fun R hR => hmax _ ⟨R,hR,rfl⟩⟩

theorem cycle_exists (hf : IsOddLinearForest F) (hn : F.sum ≤ n)
    (he : size G = forcing F n) (hb : 2 ≤ hubs F) :
    ∃ P, longestCycle G (allV n) P := by
  have hh := strict_density hf hn
  have ht := Nat.mul_le_mul_right (n-1) (by omega : 10 ≤ 8*hubs F)
  have := hf.order
  exact dense_cycle_exists (by omega) (by omega)

theorem density_length (hf : IsOddLinearForest F) (hn : F.sum ≤ n)
    (he : size G = forcing F n) (hp : longestCycle G (allV n) P) :
    8*hubs F < 5*P.length := by
  have hl := egCycle hp
  rw [countAllEdges,cardAll,he] at hl
  have hh := strict_density hf hn
  have h : 8*hubs F*(n-1) < 5*P.length*(n-1) := by rw [Nat.mul_assoc 5];omega
  exact Nat.lt_of_mul_lt_mul_right h

/-- In the all-triple extension, the desired circumference estimate at the
extra endpoint b = 4 follows directly from Erdős–Gallai and the palette. -/
theorem fiveTriple_length (he : size G = forcing F n)
    (hp : longestCycle G (allV n) P) (hb : hubs F = 4) (hk : F.sum=15)
    (hn : F.sum ≤ n) : 8 ≤ P.length := by
  have hl := egCycle hp
  rw [countAllEdges,cardAll,he] at hl
  unfold forcing target cover at hl
  rw [hb,hk,show chooseTwo (15-2)=78 by decide,show chooseTwo (4+1)=10 by decide] at hl
  apply Nat.le_of_not_gt
  intro h
  have := Nat.mul_le_mul_right (n-1) (by omega : P.length ≤ 7)
  omega

theorem triple_clique {r : Nat} (hn : b ≤ n)
    (hk : k = 2*b + (b+1)) (hc : r+l = k)
    (h₁ : chooseTwo k+2 ≤ S) (h₂ : cover b n+2 ≤ S)
    (hl : b ≤ l) (he : l+3 ≤ 2*b) :
    2*chooseTwo r + (l+2)*(n-r) < 2*S := by
  have hk' := twiceChoose k
  have hr := twiceChoose r
  have hpoly : 2*chooseTwo r + (l+2)*(2*b+1+l) + 2*((2*b-1-l)*l)
        = 2*chooseTwo k+4*b+2 := by
    have := Nat.sub_add_cancel (by omega : 1+l ≤ 2*b)
    rw [Nat.sub_sub]
    grind
  have hg := Nat.mul_le_mul_right l (by omega : 2 ≤ 2*b-1-l)
  by_cases h : n ≤ 5*b+2
  · have := Nat.mul_le_mul_left (l+2) (by omega : n-r ≤ 2*b+1+l)
    omega
  have hd : chooseTwo k + b*(n-(5*b+2)) = cover b n := by
    have hc' := cover_count hn
    have := twiceChoose (b+1)
    have := Nat.sub_add_cancel (by omega : 5*b+2 ≤ n)
    grind
  have hu := Nat.mul_le_mul_right (n-(5*b+2)) (by omega : l+2 ≤ 2*b)
  rw [show n-r = 2*b+1+l+(n-(5*b+2)) by omega,Nat.mul_add]
  rw [Nat.mul_assoc] at hu
  omega

theorem countIn_bound (G : Graph n) (B : VSet n) :
    countIn G B ≤ chooseTwo (card B) := by
  rw [←cliqueCount]
  exact sizeMono (fun _ h => h.2)

theorem cycle_range (hf : IsOddLinearForest F) (hn : F.sum ≤ n)
    (hdom : F.length ≤ hubs F ∨ 4 ≤ hubs F)
    (hav : avoids c F) (ho : Optimal c G)
    (he : size G = forcing F n) (hp : longestCycle G (allV n) P) :
    2*hubs F+2 ≤ P.length ∧ P.length+2 ≤ F.sum := by
  have hq := hf.1
  have ho' := hf.order
  have hmin := hf.minHubs
  have hb : 2 ≤ hubs F := by omega
  have hl := density_length hf hn he hp
  have hup := cycle_room hav ho (by omega) hn hp.1
  refine ⟨?_,hup⟩
  apply Nat.le_of_not_gt
  intro hshort
  let b := hubs F
  let q := F.length
  let k := F.sum-2
  let l := k-P.length
  have hk : k = 2*b+q := by unfold k b q; omega
  have hcl : P.length+l=k := by unfold l k; omega
  have hlt : P.length ≤ 2*b+1 := by unfold b;omega
  have hq' : 2 ≤ q := hq
  have hlen : 4 ≤ P.length := by omega
  have hvb : b ≤ P.length := by unfold b;omega
  have hbn : b ≤ n := by omega
  have hs₁ : chooseTwo k+2 ≤ size G := by rw [he];unfold k forcing target;omega
  have hs₂ : cover b n+2 ≤ size G := by rw [he];unfold b forcing target;omega
  have hlow : 1 ≤ l := by omega
  have hdata : l+2 ≤ 2*b ∧ 2*chooseTwo P.length + (l+2)*(n-P.length) < 2*size G := by
    have hlen' : 8*b < 5*P.length := hl
    by_cases h : q ≤ b
    · exact ⟨by omega,short_clique hbn hq' h hk hcl hs₁ hs₂ hlow (by omega)⟩
    have hqb : q=b+1 := by unfold b q at *; omega
    have hb4 : 4 ≤ b := by unfold b q at *;omega
    have ht : l+3 ≤ 2*b := by
      by_cases h4 : b=4
      · have h₄ : F.sum = 15 := by unfold k at *;omega
        have := fiveTriple_length he hp h4 h₄ hn
        omega
      omega
    rw [hqb] at hk
    exact ⟨by omega,triple_clique hbn hk hcl hs₁ hs₂ (by omega) ht⟩
  obtain ⟨B,hB⟩ := cycleBlockExists hp
  have hv := cardLe B
  have hlv := cardMono hB.2.2
  rw [cardList hp.1.2.1] at hlv
  have hcost := block_budget hav ho (by omega) hB
  rw [show F.sum-P.length=l+2 by unfold k at *;omega] at hcost
  by_cases hvc : card B = P.length
  · have hh := countIn_bound G B
    rw [hvc] at hcost hh
    omega
  have hcirc : circBelow G B (P.length+1) :=
    fun Q hQ => Nat.lt_succ_of_le (hp.2 Q ⟨hQ.1,hQ.2.1,fun _ _ => trivial,hQ.2.2.2⟩)
  have hkop := kopylovCycle hB.2.1.2.1 (by omega : P.length+1 ≤ card B)
    (by omega) hcirc
  have hcases : countIn G B ≤ h (card B) (P.length+1) 2 ∨
      countIn G B ≤ h (card B) (P.length+1) ((P.length+1-1)/2) := by omega
  rcases hcases with ha|ha
  · have hfst := first_end hlen (by omega : P.length < card B)
    by_cases h : l=1
    · have hq2 : q = 2 := by omega
      have hi := short_single hbn hq' (by unfold b;omega : q ≤ b) hk
        (by omega : P.length+1=k) hs₁ hs₂
      rw [h] at hcost
      omega
    have hmul := Nat.mul_le_mul_right (card B - P.length) (by omega : 4 ≤ l+2)
    have hsum := congrArg ((l+2)*·)
      (by omega : (card B-P.length)+(n-card B) = n-P.length)
    rw [Nat.mul_add] at hsum
    omega
  have hsec := second_end hlt (by omega : b ≤ card B) (by omega : P.length < card B)
  have hmul := Nat.mul_le_mul_right (n-card B) hdata.1
  rw [Nat.mul_assoc] at hmul
  have hg := cover_growth hv (by omega : b ≤ card B)
  omega

end
end OddForest
