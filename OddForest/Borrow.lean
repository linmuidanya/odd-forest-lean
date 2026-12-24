import OddForest.Bands

/-! Charging an exterior row with many spokes to its own neighborhood. The selected neighborhoods are pairwise disjoint. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {l t : Nat} {A B I H : VSet n} {a d p : Nat} {R : List Nat}


theorem mass_mono (f : Fin n → Nat) (h : inside A B) : mass A f≤mass B f := by
  rw [mass_diff f h]
  omega

theorem mass_pair_ge (f : Fin n → Nat) (hx : A x) (hy : A y) (hne : x≠y) :
    f x+f y≤mass A f := by
  have hh : without A x y := ⟨hy,Ne.symm hne⟩
  rw [mass_remove _ hx,mass_remove _ hh]
  omega

theorem bundle_charge {A B : VSet n} {U : Fin n → VSet n}
    (f g : Fin n → Nat) (hi : ∀ x,A x → inside (U x) B)
    (hd : ∀ x,A x → ∀ y,A y → x≠y → apart (U x) (U y))
    (hq : ∀ x,A x → d≤f x+mass (U x) g) :
    card A*d ≤ mass A f+mass B g := by
  by_cases h : 0<card A
  · obtain ⟨x,hx⟩ := cardPos h
    have hi' : ∀ v,without A x v → inside (U v) (diff B (U x)) :=
      fun v hv u hu => ⟨hi v hv.1 u hu,hd v hv.1 x hx hv.2 u hu⟩
    have ih := bundle_charge f g hi' (fun _ ha _ hb => hd _ ha.1 _ hb.1)
      (fun _ ha => hq _ ha.1)
    have h₀ := hq x hx
    rw [mass_remove _ hx,mass_diff _ (hi x hx),←removeOneCard hx,Nat.add_mul,Nat.one_mul]
    omega
  rw [show card A=0 by omega,Nat.zero_mul]
  exact Nat.zero_le _
termination_by card A
decreasing_by have := removeOneCard hx;omega

def spare (G : Graph n) (P : WalkList n) (d : Nat) (y : Fin n) :=
  d-2*valence G (verts P) y

theorem mass_spare (hd : ∀ y,A y → 2*valence G (verts P) y≤d) :
    mass A (spare G P d)+2*mass A (valence G (verts P))=card A*d := by
  rw [←mass_scale]
  exact mass_complement (fun y hy => Nat.sub_add_cancel (hd y hy))

def exceptional (G : Graph n) (P : WalkList n) (x : Fin n) (b d : Nat) :=
  fun y => tall G P x y ∧ deg G y≤b ∧ 2*valence G (verts P) x < 2*valence G (verts P) y+d

theorem Raised.few (h : Raised F c G P x l t) (ha : 2≤a) (hp : ((2*a+1)::R).Perm F)
    (hd : card (reserveSide G P x)+a+d≤2*valence G (verts P) x) :
    card (exceptional G P x (hubs F) d) ≤ a := by
  apply h.hard.supply_limit h.avoids h.opt.repr ((repSize h.opt.repr).trans h.colors)
    hp ha (A:=reserveSide G P x)
  · exact fun _ hy h' => hy.1.1 h'.1
  · exact fun _ hy => hy.2.1
  intro y hy
  rw [h.degree hy.1]
  have := hy.2.2
  omega

theorem Raised.borrow (h : Raised F c G P x l t) (hy : tall G P x y)
    (hv : hubs F < deg G y) (hx : valence G (verts P) x≤hubs F)
    (h₁ : d+P.length≤2*card (reserveSide G P x))
    (h₂ : d+2*P.length≤card (reserveSide G P x)+4*valence G (verts P) x) :
    d ≤ mass (contacts G (outside (verts P)) y) (spare G P (card (reserveSide G P x))) := by
  have hp := h.spoke.longest
  have hm := h.spoke.best P hp.1 rfl y hy.1
  have hs := valence_partition G (verts P) y
  by_cases he : 2≤valence G (outside (verts P)) y
  · obtain ⟨u,v,hu,hv,hu',hv',hne⟩ := twoAdj he
    have hh := length_three_spacing hp h.toFrame.rim.large hu hy.1 hv (adjSym hu') hv' hne
    apply Nat.le_trans _ (mass_pair_ge _ (x:=u) (y:=v) ⟨hu,hu'⟩ ⟨hv,hv'⟩ hne)
    unfold spare
    omega
  obtain ⟨u,hu⟩ := cardPos (S:=contacts G (outside (verts P)) y)
    (show 0<valence G (outside (verts P)) y by omega)
  have hh := adjacent_bound hp hy.1 hu.1 hu.2
  rw [mass_remove _ hu]
  unfold spare
  omega


theorem Raised.collect (h : Raised F c G P x l t) (ha : 2≤a)
    (hp : ((2*a+1)::R).Perm F) (hx : valence G (verts P) x≤hubs F)
    (h₁ : d+P.length≤2*card (reserveSide G P x))
    (h₂ : d+2*P.length≤card (reserveSide G P x)+4*valence G (verts P) x)
    (h₃ : card (reserveSide G P x)+a+d≤2*valence G (verts P) x)
    (h₄ : card (reserveSide G P x)+2*l+d≤2*valence G (verts P) x) :
    d*card (outside (verts P))+
      2*(size (bipart G (outside (verts P)) (verts P))+countIn G (outside (verts P))) ≤
      2*valence G (verts P) x*card (outside (verts P))+d*a := by
  let H := tall G P x
  let E := exceptional G P x (hubs F) d
  let L := shortRows G P x
  let J := card (reserveSide G P x)
  let p := valence G (verts P) x
  let U := contacts G (outside (verts P))
  let f := spare G P (2*p)
  let g := spare G P J
  have hei : inside E H := fun _ hy => hy.1
  have he : card E≤a := h.few ha hp h₃
  have hi : ∀ y,diff H E y → inside (U y) L := by
    intro y hy z hz
    exact ⟨hz.1,fun h' => h.independent y hy.1 z h' hz.2⟩
  have h₅ : ∀ y,diff H E y → ∀ z,diff H E z → y≠z → apart (U y) (U z) := by
    intro y hy z hz hne u hu hu'
    exact hne (one_contact (h.toFrame.thin hu.1) hy.1 hz.1 (adjSym hu.2) (adjSym hu'.2))
  have h₆ : ∀ y,diff H E y → d≤f y+mass (U y) g := by
    intro y hy
    by_cases hv : hubs F<deg G y
    · exact Nat.le_trans (h.borrow hy.1 hv hx h₁ h₂) (Nat.le_add_left _ _)
    have hv' : 2*valence G (verts P) y+d≤2*p := Nat.le_of_not_gt
      (fun h' => hy.2 ⟨hy.1,by omega,h'⟩)
    unfold f spare
    omega
  have hc := bundle_charge f g hi h₅ h₆
  have hL : mass L g+2*mass L (valence G (verts P))=card L*J :=
    mass_spare (fun _ hy => low_degree hy)
  have hH : mass H f+2*mass H (valence G (verts P))=card H*(2*p) := by
    apply mass_spare
    intro v hv
    exact Nat.mul_le_mul_left 2 (h.spoke.best _ h.spoke.longest.1 rfl _ hv.1)
  have h₇ : card H*d ≤ mass H f+mass L g+d*a := by
    rw [card_diff hei,Nat.add_mul,mass_diff f hei]
    have hh := Nat.mul_le_mul_right d he
    rw [Nat.mul_comm d a]
    omega
  have h₈ := Nat.mul_le_mul_left (card L) h₄
  change card L*(J+2*l+d)≤card L*(2*p) at h₈
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (card L) 2,
    Nat.mul_assoc] at h₈
  have he' : countIn G (outside (verts P)) ≤ card L*l := h.peel
  rw [mass_cut G (fun _ h h' => h h'),mass_diff _ (high_inside G P x),
    card_diff (high_inside G P x)]
  change d*(card H+card L)+2*(mass H (valence G (verts P))+mass L (valence G (verts P))+
    countIn G (outside (verts P))) ≤ 2*p*(card H+card L)+d*a
  rw [Nat.mul_add,Nat.mul_add (2*p),Nat.mul_comm d (card H),Nat.mul_comm d (card L),
    Nat.mul_comm (2*p) (card H),Nat.mul_comm (2*p) (card L)]
  omega

end
end OddForest
