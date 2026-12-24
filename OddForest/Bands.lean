import OddForest.Chain

/-! High exterior rows have disjoint neighborhoods in the exterior and avoid the successor set. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {l t : Nat} {A B I H : VSet n}


theorem Spacing.compressed (h : Spacing P A B 2) (hp : cycleOn G (allV n) P)
    (hi : OddForest.quiet G I) (ha : apart A I) (hb : apart B I) :
    card A+card B≤card (diff (verts P) I) := by
  let f (x : Fin n) := if I (step P x 1) then step P x 2 else step P x 1
  have hu : inside (unionV A B) (diff (verts P) I) := fun v hv =>
    hv.elim (fun h₁ => ⟨h.left _ h₁,ha _ h₁⟩) (fun h₁ => ⟨h.right _ h₁,hb _ h₁⟩)
  have hm : ∀ x,meet A B x → diff (diff (verts P) I) (unionV A B) (f x) := by
    intro x hx
    have hs := h.shared x hx
    have hv := h.left _ hx.1
    unfold f
    split
    · rename_i h₁
      have h₂ := step_adj hp (step_mem hv 1)
      rw [step_add h.distinct] at h₂
      exact ⟨⟨step_mem hv _,fun h => hi _ h₁ _ h h₂⟩,hs.2 2 (by decide) (by decide)⟩
    · rename_i h₁
      exact ⟨⟨step_mem hv _,h₁⟩,hs.2 1 (by decide) (by decide)⟩
  have hl := h.range
  have hn : ∀ x,meet A B x → ∀ y,meet A B y → f x=f y → x=y := by
    intro x hx y hy he
    unfold f at he
    split at he <;> split at he
    · exact step_inj h.distinct (by omega) he
    · have e : step P x 1=y := step_inj h.distinct (i:=1) (by omega)
        (by rw [step_add h.distinct];exact he)
      exact False.elim ((h.shared x hx).2 1 (by decide) (by decide) (e.symm ▸ Or.inl hy.1))
    · have e : step P y 1=x := step_inj h.distinct (i:=1) (by omega)
        (by rw [step_add h.distinct];exact he.symm)
      exact False.elim ((h.shared y hy).2 1 (by decide) (by decide) (e.symm ▸ Or.inl hx.1))
    exact step_inj h.distinct (by omega) he
  have := card_inject _ _ hm hn
  have := card_union_meet A B
  have := card_diff hu
  omega

theorem length_three_spacing (hp : longestCycle G (allV n) P) (hl : 4≤P.length)
    (hx : x∉P) (hy : y∉P) (hz : z∉P) (ha : adj G x y) (hb : adj G y z)
    (hne : x≠z) : 2*(valence G (verts P) x+valence G (verts P) z)≤P.length := by
  have hq := three_out (S:=outside (verts P)) y x z hy hx hz ha hb hne
  have hs := spacing_path hp hq (x:=x) (y:=z) (z:=3) rfl rfl (by simp) hl (by decide)
  have hc := hs.count
  have hj := cardMono hs.shared
  have := card_union_meet (contacts G (verts P) x) (contacts G (verts P) z)
  change 2*(card (contacts G (verts P) x)+card (contacts G (verts P) z))≤P.length
  omega

def tall (G : Graph n) (P : WalkList n) (x : Fin n) : VSet n :=
  fun y => y∉P ∧ card (reserveSide G P x)<2*valence G (verts P) y

def shortRows (G : Graph n) (P : WalkList n) (x : Fin n) :=
  diff (outside (verts P)) (tall G P x)

structure Raised (F : List Nat) (c : Coloring n) (G : Graph n)
    (P : WalkList n) (x : Fin n) (l t : Nat) : Prop extends Frame F c G P x l t where
  extra : 2*P.length+2≤4*valence G (verts P) x+card (reserveSide G P x)

theorem high_inside (G : Graph n) (P : WalkList n) (x : Fin n) :
    inside (tall G P x) (outside (verts P)) := fun _ h => h.1

theorem low_degree (hy : shortRows G P x y) :
    2*valence G (verts P) y≤card (reserveSide G P x) :=
  Nat.le_of_not_gt (fun h => hy.2 ⟨hy.1,h⟩)

theorem Frame.high_broad (h : Frame F c G P x l t) (hy : tall G P x y) :
    broad G P l y := by
  have hm := hy.2
  have := h.spoke.reserve_card
  have := h.spoke.ends.spaced
  exact ⟨hy.1,by omega,Or.inr (by omega)⟩


theorem Raised.off (h : Raised F c G P x l t) (hy : tall G P x y) :
    apart (contacts G (verts P) y) (side P (contacts G (verts P) x) 1) := by
  rintro v hv ⟨u,hu,rfl⟩
  have := successor_small h.spoke.longest h.spoke.external hy.1 hu hv.2
  have := hy.2
  have := h.extra
  omega

theorem Raised.degree (h : Raised F c G P x l t) (hy : tall G P x y) :
    valence G (reserveSide G P x) y=valence G (verts P) y :=
  h.spoke.reserve_degree hy.1 (by have := h.extra;have := hy.2;omega)

theorem Raised.independent (h : Raised F c G P x l t) : quiet G (tall G P x) := by
  intro y hy z hz ha
  have hp := h.spoke.longest
  have hl := hp.1.1
  have hs := spacing_path hp (edge_on ha (S:=outside (verts P)) hy.1 hz.1)
    (x:=y) (y:=z) rfl rfl (Nat.le_refl 2) (by omega) (by decide)
  have h₀ := hs.compressed hp.1 h.spoke.ends.forward.quiet (h.off hy) (h.off hz)
  change valence G (verts P) y+valence G (verts P) z≤card (reserveSide G P x) at h₀
  have := hy.2
  have := hz.2
  omega

theorem Frame.thin (h : Frame F c G P x l t) (hy : y∉P) :
    valence G (tall G P x) y≤1 :=
  Nat.le_trans (valence_mono G (fun _ => h.high_broad) y) (h.rim.thin hy)

theorem Raised.peel (h : Raised F c G P x l t) :
    countIn G (outside (verts P)) ≤ card (shortRows G P x)*l := by
  have hr := h.rim.peel (fun _ h => h) (high_inside G P x)
    (fun _ h' => (h.toFrame.high_broad h').2.1) (fun _ h' => h.toFrame.thin h'.1)
  have he := bounded_edges (G:=G) (S:=tall G P x) (p:=0) (fun u hu => by
    apply Nat.le_of_not_gt
    intro h₀
    obtain ⟨v,hv,hg⟩ := cardPos (show 0<card (contacts G (tall G P x) u) from h₀)
    exact h.independent _ hu _ hv hg)
  unfold shortRows
  rw [Nat.mul_zero] at he
  omega

theorem Raised.weight (h : Raised F c G P x l t) :
    2*(size (bipart G (outside (verts P)) (verts P))+countIn G (outside (verts P)))≤
    2*valence G (verts P) x*card (tall G P x)+
      (card (reserveSide G P x)+2*l)*card (shortRows G P x) := by
  have h₁ := mass_le (A:=tall G P x) (f:=valence G (verts P))
    (d:=valence G (verts P) x) (fun _ h' => h.spoke.best P h.spoke.longest.1 rfl _ h'.1)
  have h₂ := mass_le (A:=shortRows G P x) (f:=fun v => 2*valence G (verts P) v)
    (d:=card (reserveSide G P x)) (fun _ h => low_degree h)
  rw [mass_scale] at h₂
  have h₃ := h.peel
  rw [mass_cut G (fun _ h h' => h h'),mass_diff _ (high_inside G P x),
    Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (valence _ _ _),
    Nat.mul_comm (card (reserveSide _ _ _)),Nat.mul_comm l]
  unfold shortRows at *
  omega

end
end OddForest
