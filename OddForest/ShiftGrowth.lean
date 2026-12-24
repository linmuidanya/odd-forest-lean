import OddForest.ThreeShifts

/-! Disjoint shifted sets and the growth of their union. This elementary argument uses a single prescribed order and makes no assumption about stabilizers. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a b x y : Fin n} {i j d : Nat} {A B : VSet n}


theorem escape_estimate (hp : P.Nodup) (hc : 2 ≤ P.length)
    (A : VSet n) (j : Nat) :
    card (exits P A j) ≤ j*card (exits P A 1) := by
  induction j with
  | zero =>
    apply Nat.le_of_not_gt
    simp only [Nat.zero_mul]
    intro h
    obtain ⟨x,hx,hx'⟩ := cardPos h
    simp [hx] at hx'
  | succ j ih =>
    let U := diff (exits P A (j+1)) (exits P A 1)
    have hU : card U ≤ card (exits P A j) := by
      apply card_inject U _ (f:=fun x => step P x 2)
      · rintro x ⟨⟨hx,hx'⟩,hh⟩
        refine ⟨Classical.byContradiction (fun h => hh ⟨hx,h⟩),?_⟩
        rwa [step_add hp,show 2+2*j=2*(j+1) by omega]
      exact fun _ _ _ _ h => step_inj hp hc h
    have hsub : inside (exits P A (j+1)) (unionV (exits P A 1) U) := by
      intro x hx;by_cases h : exits P A 1 x
      · exact Or.inl h
      exact Or.inr ⟨hx,h⟩
    have := cardMono hsub
    have := card_union_le (exits P A 1) U
    rw [Nat.succ_mul]
    omega

def spread (P : WalkList n) (A : VSet n) := unionV A (side P A 2)

theorem spread_card (hp : P.Nodup) (hc : 2 ≤ P.length) (A : VSet n) :
    card (spread P A)=card A+card (exits P A 1) := by
  have he : diff (side P A 2) A=side P (exits P A 1) 2 := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,h⟩
      exact ⟨y,⟨hy,h⟩,rfl⟩
    rintro ⟨y,⟨hy,h⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,h⟩
  have h : spread P A=unionV A (diff (side P A 2) A) := by
    funext x;unfold spread unionV diff;grind
  rw [h,card_union (show apart A (diff (side P A 2) A) from fun _ h h' => h'.2 h),he,step_side hp _ hc]

theorem spread_grows (hp : P.Nodup) (hc : 2 ≤ P.length) (A : VSet n) :
    card (exits P (spread P A) 1) ≤ card (exits P A 1) := by
  have hi : inside (exits P (spread P A) 1) (side P (exits P A 1) 2) := by
    rintro x ⟨hx,h⟩
    rcases hx with hx|⟨y,hy,rfl⟩
    · exact False.elim (h (Or.inr ⟨x,hx,rfl⟩))
    exact ⟨y,⟨hy,fun hh => h (Or.inr ⟨_,hh,rfl⟩)⟩,rfl⟩
  have := cardMono hi
  rwa [step_side hp _ hc] at this

theorem spread_range (P : WalkList n) (A : VSet n) (x : Fin n) (h : spread P A x) :
    ∃ y, A y ∧ ∃ i, i≤1 ∧ step P y (2*i)=x := by
  rcases h with h|⟨y,hy,h⟩
  · exact ⟨x,h,0,by decide,by simp⟩
  exact ⟨y,hy,1,by decide,h⟩

theorem shift_growth (hp : P.Nodup) (hc : 2≤P.length) (hd : 2*d+4≤P.length)
    (ha : inside A B) (hb : inside B (verts P))
    (hh : ∀ x, A x → ∀ j, j≤2 → ¬B (step P x (2*j+2*d))) :
    d*card B + (d+2)*card A ≤ d*P.length := by
  let U := spread P A
  let V := spread P U
  have HU : inside U (exits P U (d+1)) := by
    intro x hx
    refine ⟨hx,?_⟩
    intro h
    obtain ⟨u,hu,i,hi,rfl⟩ := spread_range P A _ hx
    obtain ⟨v,hv,j,hj,he⟩ := spread_range P A _ h
    have hv' : step P u (2*(i+1-j)+2*d)=v := step_inj hp (i:=2*j) (by omega) (by
      rw [step_add hp,he,step_add hp,show 2*(i+1-j)+2*d+2*j=2*i+2*(d+1) by omega])
    exact hh u hu (i+1-j) (by omega) (hv'.symm ▸ ha _ hv)
  have hV : apart B (side P V (2*d)) := by
    rintro x hx ⟨v,hv,rfl⟩
    obtain ⟨u,hu,i,hi,rfl⟩ := spread_range P U _ hv
    obtain ⟨a,ha,j,hj,rfl⟩ := spread_range P A _ hu
    dsimp only at hx
    rw [step_add hp,step_add hp,←Nat.add_assoc,show 2*j+2*i=2*(j+i) by omega] at hx
    exact hh a ha _ (by omega : j+i≤2) hx
  have hV' : inside (unionV B (side P V (2*d))) (verts P) := by
    rintro x (hx|⟨v,hv,rfl⟩)
    · exact hb _ hx
    obtain ⟨u,hu,i,_,rfl⟩ := spread_range P U _ hv
    obtain ⟨a,ha',j,_,rfl⟩ := spread_range P A _ hu
    exact step_mem (step_mem (step_mem (hb _ (ha _ ha')) _) _) _
  have hct := cardMono hV'
  rw [cardList hp,card_union hV,step_side hp _ (show 2*d≤P.length by omega)] at hct
  have he := Nat.le_trans (cardMono HU) (escape_estimate hp hc U _)
  have hed : card (exits P U 1)≤card (exits P A 1) := spread_grows hp hc A
  have he1 : card U=card A+card (exits P A 1) := spread_card hp hc A
  have he2 : card V=card U+card (exits P U 1) := spread_card hp hc U
  rw [Nat.succ_mul] at he
  have he3 := Nat.mul_le_mul_left d hct
  rw [Nat.mul_add] at he3
  have he4 := Nat.mul_le_mul_left d hed
  have he5 := congrArg (d*·) (he2.trans (by rw [he1] :
    card U+card (exits P U 1) = card A+card (exits P A 1)+card (exits P U 1)))
  rw [Nat.mul_add,Nat.mul_add] at he5
  rw [Nat.add_mul]
  omega

end
end OddForest
