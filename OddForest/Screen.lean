import OddForest.TrianglePay
import OddForest.BothSides

/-! Retain the better endpoint of each external pair. The cut and count comparisons use different sharp bounds for that same selection. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n} {H U : VSet n} {l k p δ : Nat} {f : Fin n → Nat}


theorem trim_pairs {S : VSet n} (hd : ∀ v, S v → valence G S v≤1)
    (he : ∀ x, S x → ∀ y, S y → adj G x y → 3*(f x+f y)≤2*k) :
    ∃ U, inside U S ∧ quiet G U ∧ card S=card U+countIn G S ∧
      mass S f≤mass U f+k/3*countIn G S := by
  by_cases hh : 0<countIn G S
  · obtain ⟨x,hx,hy,hf⟩ : ∃ x, S x ∧ 0<valence G S x ∧ 3*f x≤k := by
      obtain ⟨x,y,hx,hy,hxy⟩ := exterior_exists hh
      have := he _ hx _ hy hxy
      by_cases hx' : 3*f x≤k
      · exact ⟨x,hx,valence_pos hy hxy,hx'⟩
      exact ⟨y,hy,valence_pos hx (adjSym hxy),by omega⟩
    have hi : inside (without S x) S := fun _ h => h.1
    obtain ⟨U,hu,hq,hc,hm⟩ := trim_pairs (S:=without S x)
      (fun v hv => Nat.le_trans (valence_mono G hi v) (hd _ hv.1))
      (fun _ h _ h' => he _ h.1 _ h'.1)
    have hdeg : valence G S x=1 := by have := hd _ hx;omega
    refine ⟨U,fun _ h => (hu _ h).1,hq,?_,?_⟩
    · rw [vertex_charge G hx,hdeg,←removeOneCard hx];omega
    rw [vertex_charge G hx,hdeg,Nat.mul_succ,mass_remove f hx]
    omega
  refine ⟨S,fun _ h => h,?_,by omega,by omega⟩
  intro x hx y hy ha
  have := vertex_charge G hx
  have := valence_pos hy ha
  omega
termination_by card S
decreasing_by have := removeOneCard hx;omega

def screened (G : Graph n) (P : WalkList n) (l δ : Nat) : VSet n :=
  fun y => y∉P ∧ δ+1<valence G (verts P) y ∧
    (l=1 ∨ P.length<4*valence G (verts P) y)

structure Screen (G : Graph n) (P : WalkList n) (U : VSet n) (l δ d e : Nat) : Prop where
  insideY : inside U (outside (verts P))
  quietU : quiet G U
  highU : ∀ v, U v → δ+1<valence G (verts P) v
  count : card (outside (verts P))=card U+d+e
  cut : size (bipart G (outside (verts P)) (verts P)) ≤
    mass U (valence G (verts P))+(P.length/3)*e+d*
      (if l=1 then δ+1 else P.length/4)
  outer : 2*countIn G (outside (verts P)) ≤ 2*e+(l+1)*d
  total : ∀ p, (∀ v, v∉P → valence G (verts P) v≤p) →
    3*size (bipart G (outside (verts P)) (verts P))+3*e*p ≤
    3*card U*p+2*P.length*e+3*d*(if l=1 then δ+1 else P.length/4)

theorem Rim.screen (h : Rim G P l) (hl : l≤2) (hk : 4*(δ+1)≤P.length) :
    ∃ U d e, Screen G P U l δ d e := by
  let Y := outside (verts P)
  let H := screened G P l δ
  let f := valence G (verts P)
  let m := if l=1 then δ+1 else P.length/4
  have h₀ := h.positive
  have hi : inside H Y := fun _ h => h.1
  have h₁ : inside H (broad G P l) := fun _ h => ⟨h.1,by have := h.2.1;omega,h.2.2⟩
  have h₂ : ∀ v, Y v → valence G H v≤1 :=
    fun v hv => Nat.le_trans (valence_mono G h₁ v) (h.thin hv)
  have h₃ : ∀ x, H x → ∀ y, H y → adj G x y → 3*(f x+f y)≤2*P.length := by
    intro x hx y hy ha
    have := adjacent_bound h.longest hx.1 hy.1 ha
    have := adjacent_bound h.longest hy.1 hx.1 (adjSym ha)
    unfold f;omega
  obtain ⟨U,hu,hq,he,he'⟩ := trim_pairs (fun _ hv => h₂ _ (hi _ hv)) h₃
  have h₄ : 2*countIn G Y≤2*countIn G H+(l+1)*card (diff Y H) := by
    have h₅ : ∀ v, H v → 0<valence G (verts P) v := fun v hv => (h₁ v hv).2.1
    have h₆ : ∀ v, diff Y H v → valence G H v≤1 := fun _ h => h₂ _ h.1
    rcases show l=1 ∨ l=2 by omega with ht|ht
    · have := h.peel (fun _ h => h) hi h₅ h₆
      rw [ht] at this ⊢
      unfold Y
      omega
    rw [ht] at h ⊢
    exact h.peel_two (fun _ h => h) hi h₅ h₆
  have h₇ : mass (diff Y H) f ≤ card (diff Y H)*m := by
    apply mass_le
    intro v hv
    apply Nat.le_of_not_gt
    intro hf
    unfold f m at hf
    apply hv.2
    split at hf
    · exact ⟨hv.1,hf,Or.inl (by assumption)⟩
    exact ⟨hv.1,by omega,Or.inr (by omega)⟩
  refine ⟨U,card (diff Y H),countIn G H,fun _ h => hi _ (hu _ h),hq,fun _ h => (hu _ h).2.1,
    ?_,?_,h₄,?_⟩
  · have hc := card_diff hi
    change card Y=_
    omega
  · rw [mass_cut G (fun _ h h' => h h'),mass_diff _ hi]
    change mass H f+mass (diff Y H) f≤mass U f+P.length/3*countIn G H+card (diff Y H)*m
    omega
  intro p hp
  have hh := matching_charge (G:=G) (S:=H) (f:=f) (a:=2*p-2*P.length/3)
    (fun _ h => h₂ _ (hi _ h)) (fun _ h => hp _ (hi _ h))
    (fun x hx y hy hxy => by
      have := h₃ x hx y hy hxy
      have hxx : f x≤p := hp _ hx.1
      have hyy : f y≤p := hp _ hy.1
      omega)
  have hlow : 6*p ≤ 3*(2*p-2*P.length/3)+2*P.length := by omega
  have hmul := Nat.mul_le_mul_right (countIn G H) hlow
  rw [mass_cut G (fun _ h h' => h h'),mass_diff _ hi]
  change 3*(mass H f+mass (diff Y H) f)+3*countIn G H*p ≤
    3*card U*p+2*P.length*countIn G H+3*card (diff Y H)*m
  rw [he,Nat.add_mul] at hh
  grind

end
end OddForest
