import OddForest.Windows

/-! One missing vertex relative to the clique order. An exterior edge cannot support two nonlow endpoints. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n}


theorem high_at_one (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (hp : longestCycle G (allV n) P) (hl : P.length+3=F.sum)
    (he : countIn G (outside (verts P)) ≤ 1) :
    card (diff (outside (verts P)) (low F G)) ≤ 1 := by
  let Y := outside (verts P)
  have ht := hf.order
  have h₀ := allowance_lower hq
  have hc : ∀ v, Y v → ¬low F G v →
      valence G Y v = 1 ∧ (P.length/2)≤valence G (verts P) v := by
    intro v hv hd
    have h := vertex_charge G hv
    have hp' := spoke_bound hp (x:=v) hv
    have := valence_partition G (verts P) v
    unfold low at hd
    unfold Y at *
    omega
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨x,y,⟨hx,hx'⟩,⟨hy,hy'⟩,hxy⟩ := twoIn h
  have h₁ := hc _ hx hx'
  have h₂ := hc _ hy hy'
  have hxy' : adj G x y := by
    obtain ⟨z,hz,hay⟩ := cardPos (S:=contacts G Y y) (by change 0<valence G Y y;omega)
    by_cases h : z=x
    · exact h ▸ adjSym hay
    have hz' : without Y x z := ⟨hz,h⟩
    have hy' : without Y x y := ⟨hy,hxy.symm⟩
    have := valence_pos hz' hay
    have := vertex_charge G hy'
    have := vertex_charge G (show Y x from hx)
    change countIn G Y ≤ 1 at he
    omega
  have := adjacent_bound hp hx hy hxy'
  have := hf.2.order
  omega

theorem triple_at_one (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (hav : avoids c F) (hr : rep c G) (he : size G=forcing F n) (hk : 3∈F)
    (hc : LocalTriples F G) (ht : TopSpoke G P x) (hl : P.length+3=F.sum) : False := by
  have hp := ht.longest
  have e := exterior_one hav hr hk hp.1 hl
  have hh := high_at_one hf hq hp hl e
  have h3 : ∀ a ∈ P, valence G (outside (verts P)) a ≤ 3 := by
    intro a _
    exact Nat.le_trans (valence_cover G _ _ a) (Nat.add_le_add (hc.neighbors a) hh)
  have h := cycle_accounts G hp.1
  have hw := outside_order hf he hp.1
  have hs := clique_step he
  have hb := hf.minHubs
  have hlen := hf.2.order
  rw [show F.sum-2=P.length+1 by omega,nextChoose] at hs hw
  by_cases hd : 2≤valence G (verts P) x
  · have := ht.base hd
    have := paired_cut hav hr hk hp hl h3
    omega
  have hc' := ht.cut
  have := Nat.mul_le_mul_left (card (outside (verts P)))
    (show valence G (verts P) x≤1 by omega)
  rw [Nat.mul_one] at this
  omega

end
end OddForest
