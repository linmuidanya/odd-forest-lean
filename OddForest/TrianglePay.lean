import OddForest.FullRows

/-! Sharp exterior cost with two positions of slack. A low row attached to the high set is either removable or part of a triangle. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z w : Fin n} {H A : VSet n}


theorem Rim.neighbor_pair (h : Rim G P 2) (hi : inside S (outside (verts P)))
    (hx : S x) (hy : S y) (hz : S z) (hx' : 0<valence G (verts P) x)
    (hxy : adj G x y) (hyz : adj G y z) (hne : x≠z)
    (hw : S w) (hzw : adj G z w) : w=x ∨ w=y := by
  by_cases h₁ : w=x
  · exact .inl h₁
  by_cases h₂ : w=y
  · exact .inr h₂
  have hp := three_out z y w hz hy hw hyz hzw (Ne.symm h₂)
  have hq := pathPrepend hp rfl hxy hx (by simp [adjNe hxy,hne,Ne.symm h₁])
  have := h.rooted hi hq (x:=x) rfl hx'
  simp at this

theorem Rim.peel_two {S : VSet n} (h : Rim G P 2) (hi : inside S (outside (verts P)))
    (hi' : inside H S) (ha : ∀ x, H x → 0<valence G (verts P) x)
    (hd : ∀ y, diff S H y → valence G H y≤1) :
    2*countIn G S ≤ 2*countIn G H+3*card (diff S H) := by
  have hc := card_diff hi'
  by_cases hlow : ∃ y, diff S H y ∧ valence G S y≤1
  · obtain ⟨y,hy,hk⟩ := hlow
    have hi₁ : inside (without S y) (outside (verts P)) := fun _ h => hi _ h.1
    have hi₂ : inside H (without S y) := fun x hx =>
      ⟨hi' _ hx,fun hh => hy.2 (hh ▸ hx)⟩
    have hr := h.peel_two hi₁ hi₂ ha (fun _ h => hd _ ⟨h.1.1,h.2⟩)
    have := removeOneCard hy.1
    have := card_diff hi₂
    rw [vertex_charge G hy.1]
    omega
  have hm : ∀ y, diff S H y → 2≤valence G S y :=
    fun y hy => Nat.le_of_not_gt (fun h => hlow ⟨y,hy,by omega⟩)
  by_cases he : ∃ y, diff S H y ∧ 0<valence G H y
  · obtain ⟨y,hy,hy'⟩ := he
    obtain ⟨x,hx,hxy⟩ := cardPos (S:=contacts G H y) hy'
    have hv := valence_add G hi' y
    have hv' := hd _ hy
    have hv'' := hm _ hy
    obtain ⟨z,hz,hyz⟩ := cardPos (S:=contacts G (diff S H) y)
      (show 0<valence G (diff S H) y by omega)
    have hxz : x≠z := fun he => hz.2 (he ▸ hx)
    have h₁ {w : Fin n} := h.neighbor_pair (w:=w) hi (hi' _ hx) hy.1 hz.1 (ha _ hx) (adjSym hxy) hyz hxz
    have haz : adj G x z := by
      obtain ⟨v,w,hv,hw,hvz,hwz,hne⟩ := twoAdj (hm _ hz)
      rcases h₁ hv hvz with rfl|rfl
      · exact adjSym hvz
      rcases h₁ hw hwz with rfl|rfl
      · exact adjSym hwz
      exact False.elim (hne rfl)
    have h₂ {w : Fin n} := h.neighbor_pair (w:=w) hi (hi' _ hx) hz.1 hy.1 (ha _ hx) haz (adjSym hyz)
      (fun he => hy.2 (he ▸ hx))
    have hyd : valence G S y≤2 := by
      have hle : valence G S y≤card (verts [x,z]) := cardMono (S:=contacts G S y)
        (fun _ h => by simp [verts,h₂ h.1 h.2])
      rw [cardList (by simp [hxz])] at hle
      exact hle
    have hzd : valence G (without S y) z≤1 := by
      have hle : valence G (without S y) z≤card (verts [x]) :=
        cardMono (S:=contacts G (without S y) z)
        (fun _ h => by simp [verts,(h₁ h.1.1 h.2).resolve_right h.1.2])
      rw [cardList (by simp)] at hle
      exact hle
    let T := without (without S y) z
    have hz' : without S y z := ⟨hz.1,(adjNe hyz).symm⟩
    have hi₁ : inside T (outside (verts P)) := fun _ h => hi _ h.1.1
    have hi₂ : inside H T := fun x hx =>
      ⟨⟨hi' _ hx,fun hh => hy.2 (hh ▸ hx)⟩,fun hh => hz.2 (hh ▸ hx)⟩
    have hr := h.peel_two hi₁ hi₂ ha (fun _ h => hd _ ⟨h.1.1.1,h.2⟩)
    have := removeOneCard hy.1
    have := removeOneCard hz'
    have := card_diff hi₂
    rw [vertex_charge G hy.1,vertex_charge G hz']
    unfold T at *
    omega
  have hq := cut_le G (X:=diff S H) (Y:=H) (k:=0) (fun _ hx => hx.2)
    (fun y hy => Nat.le_of_not_gt fun h => he ⟨_,hy,h⟩)
  rw [bipartFlip,Nat.mul_zero] at hq
  rw [split_pairs G hi']
  by_cases hv : 0<card (diff S H)
  · have := h.edges (S:=diff S H) (fun _ h => hi _ h.1) hv
    omega
  have := countIn_bound G (diff S H)
  rw [Nat.eq_zero_of_not_pos hv] at this
  have : chooseTwo 0=0 := by decide
  omega
termination_by card S
decreasing_by
  all_goals
    have := removeOneCard hy.1
    try have := removeOneCard hz'
    omega

end
end OddForest
