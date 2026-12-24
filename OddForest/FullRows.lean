import OddForest.SpokeExclusion
import OddForest.CutRestore

/-! Counting full, isolated exterior rows when the maximum number of spokes is exactly b. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b l p r : Nat} {x y z : Fin n} {f : Fin n → Nat} {A H : VSet n}


theorem one_contact (h : valence G S x ≤ 1) (hy : S y) (hz : S z)
    (h₁ : adj G x y) (h₂ : adj G x z) : y=z := by
  apply Classical.byContradiction
  intro hh
  have h₃ : contacts G S x z := ⟨hz,h₂⟩
  have := removeOneCard h₃
  have := removeOneCard (X:=without (contacts G S x) z) (x:=y) ⟨⟨hy,h₁⟩,hh⟩
  change card (contacts G S x)≤1 at h
  omega

theorem isolated_matching {S : VSet n} (h : ∀ v, S v → valence G S v≤1)
    (hf : ∀ v, S v → f v≤p) (hr : 1≤r)
    (he : ∀ x, S x → ∀ y, S y → adj G x y → 2+r*(f x+f y+1)≤r*(2*p)) :
    ∃ U, inside U S ∧ (∀ v, U v → f v=p ∧ valence G S v=0) ∧
      card S + r*(mass S f+countIn G S) ≤ card U + r*(card S*p) := by
  by_cases h' : 0<countIn G S
  · obtain ⟨x,y,hx,hy,hxy⟩ := exterior_exists h'
    have hy' : without S x y := ⟨hy,(adjNe hxy).symm⟩
    let B := without (without S x) y
    have hi : inside B S := fun _ h => h.1.1
    have hz (v : Fin n) (hv : B v) : valence G S v=valence G B v := by
      apply congrArg card
      funext z
      apply propext
      refine ⟨fun h' => ⟨⟨⟨h'.1,?_⟩,?_⟩,h'.2⟩,fun h' => ⟨hi _ h'.1,h'.2⟩⟩
      · rintro rfl
        exact hv.2 (one_contact (h _ hx) (hi _ hv) hy (adjSym h'.2) hxy)
      rintro rfl
      exact hv.1.2 (one_contact (h _ hy) (hi _ hv) hx (adjSym h'.2) (adjSym hxy))
    obtain ⟨U,hu,hd,hc⟩ := isolated_matching (S:=B)
      (fun v hv => Nat.le_trans (valence_mono G hi v) (h _ (hi _ hv)))
      (fun _ hv => hf _ (hi _ hv)) hr
      (fun _ hu _ hv => he _ (hi _ hu) _ (hi _ hv))
    refine ⟨U,fun _ h' => hi _ (hu _ h'),fun v h' => by rw [hz v (hu v h')];exact hd v h',?_⟩
    have hx₁ := h x hx
    have hy₁ := h y hy
    have hy₂ : valence G (without S x) y=0 := by
      apply Nat.eq_zero_of_not_pos
      intro h'
      obtain ⟨z,hz,hzy⟩ := cardPos (S:=contacts G (without S x) y) h'
      exact hz.2 (one_contact hy₁ hz.1 hx hzy (adjSym hxy))
    have h₁ := he _ hx _ hy hxy
    have h₂ := Nat.mul_le_mul_left r hx₁
    unfold B at hc
    rw [mass_remove f hx,mass_remove f hy',←removeOneCard hx,←removeOneCard hy',
      vertex_charge G hx,vertex_charge G hy',hy₂]
    grind
  let U : VSet n := fun v => S v ∧ f v=p
  have hi : inside U S := fun _ h => h.1
  have h₀ : countIn G S=0 := Nat.eq_zero_of_not_pos h'
  refine ⟨U,hi,fun v hv => ⟨hv.2,?_⟩,?_⟩
  · have := vertex_charge G hv.1
    omega
  have h₁ := mass_le (A:=U) (f:=f) (d:=p) (fun _ h => Nat.le_of_eq h.2)
  have h₂ := mass_le (A:=diff S U) (f:=fun v => f v+1) (d:=p) (fun v hv => by
    have hh := hf _ hv.1
    have hh' : f v ≠ p := fun he => hv.2 ⟨hv.1,he⟩
    omega)
  rw [mass_add (g:=f) (h:=fun _ => 1) (fun _ _ => rfl),mass_const,Nat.mul_one] at h₂
  rw [h₀,Nat.add_zero,card_diff hi,mass_diff _ hi,Nat.add_mul]
  have h₃ := Nat.mul_le_mul_left r (Nat.add_le_add h₁ h₂)
  have h₄ := Nat.mul_le_mul_right (card (diff S U)) hr
  rw [Nat.one_mul] at h₄
  rw [←Nat.add_assoc,Nat.mul_add r (_+_)] at h₃
  omega
termination_by card S
decreasing_by have := removeOneCard hx;have := removeOneCard hy';omega


theorem mass_scale {S : VSet n} (f : Fin n → Nat) (r : Nat) :
    mass S (fun v => r*f v)=r*mass S f := by
  by_cases h : 0<card S
  · obtain ⟨v,hv⟩ := cardPos h
    rw [mass_remove _ hv,mass_remove _ hv,mass_scale (S:=without S v) f r,Nat.mul_add]
  have he : vertices S=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h)
  simp [mass,he]
termination_by card S
decreasing_by have := removeOneCard hv;omega

theorem Rim.isolated (h : Rim G P l) (hf : ∀ v, v∉P → valence G (verts P) v≤p)
    (hr : 1≤r) (he : ∀ x, x∉P → ∀ y, y∉P → adj G x y →
      2+r*(valence G (verts P) x+valence G (verts P) y+1)≤r*(2*p))
    (hv : ∀ v, diff (outside (verts P)) (broad G P l) v →
      2+r*(valence G (verts P) v+l)≤r*p) :
    ∃ U, inside U (outside (verts P)) ∧ (∀ v, U v → valence G (verts P) v=p ∧ deg G v=p) ∧
      card (outside (verts P)) +
      r*(size (bipart G (outside (verts P)) (verts P))+countIn G (outside (verts P))) ≤
      card U+r*(card (outside (verts P))*p) := by
  let H := broad G P l
  let V := diff (outside (verts P)) H
  have hi : inside H (outside (verts P)) := broad_inside G P l
  obtain ⟨B,hB,hz,hc⟩ := isolated_matching (S:=H) (G:=G) (f:=valence G (verts P))
    (fun _ hy => h.thin hy.1) (fun _ hy => hf _ hy.1) hr
    (fun _ hy _ hz => he _ hy.1 _ hz.1)
  let U : VSet n := fun v => B v ∧ valence G V v=0
  have hu : inside U B := fun _ h => h.1
  refine ⟨U,fun _ h => hi _ (hB _ h.1),fun v h => ⟨(hz _ h.1).1,?_⟩,?_⟩
  · rw [valence_partition G (verts P),valence_add G hi,(hz _ h.1).1,(hz _ h.1).2,h.2]
    omega
  have hd : card B ≤ card U+card V := by
    have ha : apart (diff B U) V := fun _ hx hy => hy.2 (hB _ hx.1)
    have hl := cut_ge G ha (p:=1) (fun _ hx =>
      Nat.pos_of_ne_zero (fun he => hx.2 ⟨hx.1,he⟩))
    rw [bipartFlip,Nat.mul_one] at hl
    have h' := cut_le G (X:=V) (Y:=diff B U) (k:=1) (fun _ hx hy => ha _ hy hx)
      (fun _ hy => Nat.le_trans (valence_mono G (S:=diff B U) (fun _ h => hB _ h.1) _)
        (h.thin hy.1))
    rw [Nat.mul_one] at h'
    have := card_diff hu
    omega
  have hp := h.broad_pay
  have hV := mass_le hv
  rw [mass_add (g:=fun _ => 2) (h:=fun v => r*(valence G (verts P) v+l)) (fun _ _ => rfl),
    mass_const,mass_scale,mass_add (g:=valence G (verts P)) (h:=fun _ => l)
      (fun _ _ => rfl),mass_const] at hV
  have hb : countIn G (outside (verts P)) ≤ countIn G H + card V*l := hp
  have hh := Nat.mul_le_mul_left r hb
  rw [mass_cut G (fun _ hv h => hv h),mass_diff _ hi,card_diff hi]
  change card H+card V+r*(mass H _+mass V _+_)≤card U+r*((card H+card V)*p)
  change card V*2+r*(mass V _+card V*l)≤card V*(r*p) at hV
  grind

end
end OddForest
