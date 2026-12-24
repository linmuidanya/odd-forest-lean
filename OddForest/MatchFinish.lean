import OddForest.TwoMissing

/-! In the four-path equality case the saturated center has at least four exterior neighbours. Their four matched mates have no spokes. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x a : Fin n}


theorem four_shortfall (hf : IsOddLinearForest F) (h4 : F.length=4)
    (he : size G=forcing F n) (hc : LocalTriples F G)
    (ht : TopSpoke G P x) (hl : P.length+4=F.sum)
    (hm : ∀ y, outside (verts P) y → valence G (outside (verts P)) y≤1)
    (ha : a∈P) (ha' : 2<valence G (outside (verts P)) a) : False := by
  let Y := outside (verts P)
  let A := contacts G Y a
  let Z : VSet n := fun v => Y v ∧ valence G (verts P) v=0
  have hp := ht.longest
  have ho := hf.order
  have hminor : inside Y (fun v => deg G v ≤ hubs F+2) := by
    intro v hv
    have := valence_partition G (verts P) v
    have := spoke_bound hp (x:=v) hv
    have := hm v hv
    omega
  obtain ⟨hb,hn,hdeg,hfull⟩ := hc.four h4 a (Nat.lt_of_lt_of_le ha' (valence_mono G hminor a))
  have hw := cardOutside (verts P)
  rw [cardList hp.1.2.1] at hw
  have hY : card Y=9 := by unfold Y;omega
  have hA : 4≤card A := by
    have := valence_ub G (S:=verts P) ha
    rw [cardList hp.1.2.1] at this
    have := valence_partition G (verts P) a
    change 4≤valence G (outside (verts P)) a
    omega
  have hf' : ∀ y, A y → valence G (verts P) y=hubs F+1 ∧ valence G Y y=1 := by
    intro y hy
    have := hfull y hy.2 (hminor _ hy.1)
    have := valence_partition G (verts P) y
    have := spoke_bound hp (x:=y) hy.1
    have := hm y hy.1
    unfold Y;omega
  have hz : inside Z Y := fun _ h => h.1
  have hd : apart A Z := by
    intro u hu hu'
    have := hu'.2
    have := (hf' _ hu).1
    omega
  have hZ := matching_trade (show inside A Y from fun _ h => h.1) hz hd hm (by
    intro u hu
    obtain ⟨hu',hv⟩ := hf' _ hu
    obtain ⟨v,hv',ha'⟩ := cardPos (S:=contacts G Y u)
      (show 0<valence G Y u by omega)
    have := adjacent_bound hp hu.1 hv' ha'
    exact ⟨v,⟨hv',by omega⟩,ha'⟩)
  have hcap := active_count G (A:=diff Y Z) (S:=Y) (T:=verts P)
    (d:=hubs F+1) (fun _ hy hy' => hy hy')
    (fun z hz => by have := spoke_bound hp (x:=z) hz;omega)
    (fun _ h => h.1) (fun _ h h' => ⟨h,fun h => Nat.ne_of_gt h' h.2⟩)
  have := card_diff hz
  have hmul := Nat.mul_le_mul_right (hubs F+1) (show card (diff Y Z)≤5 by omega)
  obtain ⟨u,hu⟩ := cardPos (S:=A) (by omega)
  have := ht.best _ hp.1 rfl u hu.1
  have := (hf' _ hu).1
  have := ht.ends.spaced
  have hm' : valence G (verts P) x=hubs F+1 := by omega
  have hmiss := ht.ends.basic (by omega)
  rw [hm',show P.length-(hubs F+1)-1=hubs F by omega] at hmiss
  obtain ⟨hs,_⟩ := window_two hf (by omega) he hp.1 hl
  have hm₁ := bounded_edges hm
  change 2*size (bipart G Y (verts P)) + 2*countIn G Y = _ at hs
  change 2*countIn G Y ≤ card Y*1 at hm₁
  rcases hb with h|h <;> rw [h] at hmiss <;> omega

theorem triple_at_two (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (hav : avoids c F) (ho : Optimal c G) (he : size G=forcing F n) (hk : 3∈F)
    (hc : LocalTriples F G) (ht : TopSpoke G P x) (hl : P.length+4=F.sum) : False := by
  have hp := ht.longest
  have hm := two_matching hf hq hav ho he hk ht hl
  have h₀ := hf.order
  have h₁ := hf.2.order
  have hcut : ∀ a, verts P a → valence G (outside (verts P)) a≤2 := by
    intro a ha
    by_cases h4 : F.length=4
    · exact Nat.le_of_not_gt (four_shortfall hf h4 he hc ht hl hm ha)
    apply hc.bound
    intro v hv
    have := spoke_bound hp (x:=v) hv
    have := valence_partition G (verts P) v
    have := hm v hv
    have := (allowance_lower hq).2.1 h4
    unfold low;omega
  obtain ⟨hs,hw⟩ := window_two hf hq he hp.1 hl
  have hh := bounded_edges hm
  by_cases hd : 2≤valence G (verts P) x
  · have := ht.base hd
    have h := cut_le G (fun _ ha hb => hb ha : apart (verts P) (outside (verts P))) hcut
    rw [bipartFlip,cardList hp.1.2.1] at h
    omega
  have := ht.cut
  have := Nat.mul_le_mul_left (card (outside (verts P))) (show valence G (verts P) x≤1 by omega)
  rw [Nat.mul_one] at this
  omega

end
end OddForest
