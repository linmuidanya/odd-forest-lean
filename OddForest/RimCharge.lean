import OddForest.Rim

/-! Charging exterior matching edges against the missed cycle incidences of their endpoints. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {l p a r : Nat} {f : Fin n → Nat} {H : VSet n}


theorem matching_charge {S : VSet n} (h : ∀ v, S v → valence G S v ≤ 1)
    (hf : ∀ v, S v → f v ≤ p)
    (he : ∀ x, S x → ∀ y, S y → adj G x y → f x+f y+a≤2*p) :
    mass S f + a*countIn G S ≤ card S*p := by
  by_cases h' : 0<countIn G S
  · obtain ⟨x,y,hx,hy,hxy⟩ := exterior_exists h'
    have hy' : without S x y := ⟨hy,(adjNe hxy).symm⟩
    have hs := egVertexDelete G S x
    have ht := egVertexDelete G (without S x) y
    rw [←valence_in G hx] at hs
    rw [←valence_in G hy'] at ht
    have hx₁ := h x hx
    have hy₁ := h y hy
    have hy₂ : valence G (without S x) y=0 := by
      by_cases hz : 0 < valence G (without S x) y
      · obtain ⟨z,hz,hzy⟩ := cardPos (S:=contacts G (without S x) y) hz
        have hi : inside (contacts G (without S x) y) (contacts G S y) :=
          fun _ h => ⟨h.1.1,h.2⟩
        have hi' : contacts G S y x := ⟨hx,adjSym hxy⟩
        have := removeOneCard hi'
        have hc : 0<card (without (contacts G S y) x) :=
          by
            have := removeOneCard (X:=without (contacts G S y) x) (x:=z) ⟨hi _ ⟨hz,hzy⟩,hz.2⟩
            omega
        change card (contacts G S y)≤1 at hy₁
        omega
      omega
    let U := without (without S x) y
    have hi : inside U S := fun _ h => h.1.1
    have hh := matching_charge (S:=U)
      (fun v hv => Nat.le_trans (valence_mono G hi v) (h _ (hi _ hv)))
      (fun _ hv => hf _ (hi _ hv))
      (fun _ hu _ hv => he _ (hi _ hu) _ (hi _ hv))
    have h₁ := he _ hx _ hy hxy
    have h₂ := Nat.mul_le_mul_left a (show countIn G S ≤ countIn G U + 1 by unfold U;omega)
    rw [Nat.mul_add,Nat.mul_one] at h₂
    rw [mass_remove f hx,mass_remove f hy',←removeOneCard hx,←removeOneCard hy',
      Nat.succ_mul,Nat.succ_mul]
    unfold U at hh h₂
    omega
  have := mass_le hf
  simpa [Nat.eq_zero_of_not_pos h'] using this
termination_by card S
decreasing_by
  have := removeOneCard hx
  have := removeOneCard hy'
  omega

def broad (G : Graph n) (P : WalkList n) (l : Nat) : VSet n :=
  fun x => x∉P ∧ 0<valence G (verts P) x ∧ (l=1 ∨ P.length<4*valence G (verts P) x)

theorem Rim.fork (h : Rim G P l) (hy : y∉P) (hx : broad G P l x)
    (hz : broad G P l z) (hxy : adj G x y) (hyz : adj G y z) (hne : x≠z) :
    False := by
  have hq := three_out (S:=outside (verts P)) y x z hy hx.1 hz.1 hxy hyz hne
  have hh := h.rooted (fun _ h => h) hq (x:=x) rfl hx.2.1
  simp only [List.length_cons,List.length_nil] at hh
  have hd := spacing_path h.longest hq (x:=x) (y:=z) (z:=3) rfl rfl (by simp)
    h.large (by decide)
  have he := hd.count
  have hI := cardMono hd.shared
  have hc := card_union_meet (contacts G (verts P) x) (contacts G (verts P) z)
  have hx' := hx.2.2.resolve_left (by omega)
  have hz' := hz.2.2.resolve_left (by omega)
  change P.length<4*card (contacts G (verts P) x) at hx'
  change P.length<4*card (contacts G (verts P) z) at hz'
  omega

theorem Rim.thin (h : Rim G P l) (hy : y∉P) :
    valence G (broad G P l) y≤1 := by
  apply Nat.le_of_not_gt
  intro he
  obtain ⟨x,z,hx,hz,hxy,hyz,hne⟩ := twoAdj he
  exact h.fork hy hx hz (adjSym hxy) hyz hne

theorem broad_inside (G : Graph n) (P : WalkList n) (l : Nat) :
    inside (broad G P l) (outside (verts P)) := fun _ h => h.1

theorem Rim.broad_pay (h : Rim G P l) :
    countIn G (outside (verts P)) ≤ countIn G (broad G P l)+
      card (diff (outside (verts P)) (broad G P l))*l :=
  h.peel (fun _ h => h) (broad_inside G P l) (fun _ h => h.2.1) (fun _ hy => h.thin hy.1)

theorem Rim.broad_charge (h : Rim G P l) (hmax : ∀ v, v∉P → valence G (verts P) v≤p)
    (hc : 2*P.length+3*a≤6*p+2) (hl : 0<l → l=1 ∧ a≤p ∨ P.length<4*(p+1-a*l) ∧ a*l≤p) :
    size (bipart G (outside (verts P)) (verts P)) + a*countIn G (outside (verts P))
      ≤ card (outside (verts P))*p := by
  let H := broad G P l
  let S := diff (outside (verts P)) H
  have hi := broad_inside G P l
  have he := matching_charge (S:=H) (G:=G) (f:=valence G (verts P)) (p:=p) (a:=a)
    (fun _ hh => h.thin hh.1) (fun _ hh => hmax _ hh.1) (fun x hx y hy had => by
      have h₁ := adjacent_bound h.longest hx.1 hy.1 had
      have h₂ := adjacent_bound h.longest hy.1 hx.1 (adjSym had)
      omega)
  have hl' : ∀ v, S v → valence G (verts P) v+a*l≤p := by
    intro v hv
    have hm := hmax v hv.1
    rcases hl h.positive with ⟨h',h''⟩|⟨h',h''⟩
    · rw [h',Nat.mul_one]
      by_cases ha' : 0<valence G (verts P) v
      · exact False.elim (hv.2 ⟨hv.1,ha',Or.inl h'⟩)
      omega
    by_cases ha' : valence G (verts P) v+a*l≤p
    · exact ha'
    exact False.elim (hv.2 ⟨hv.1,by omega,Or.inr (by omega)⟩)
  have hv := mass_le (f:=fun v => valence G (verts P) v+a*l) hl'
  rw [mass_add (g:=valence G (verts P)) (h:=fun _ => a*l) (fun _ _ => rfl),mass_const] at hv
  rw [mass_cut G (fun _ h h' => h h'),mass_diff _ hi,card_diff hi,Nat.add_mul]
  have hu := Nat.mul_le_mul_left a h.broad_pay
  rw [Nat.mul_add,←Nat.mul_assoc a (card _),Nat.mul_comm a (card _),Nat.mul_assoc] at hu
  unfold S H at hv
  unfold H at he
  omega

theorem Rim.edge_budget (h : Rim G P l) (hmax : ∀ v, v∉P → valence G (verts P) v≤p)
    (h₁ : 1≤p) (hw : 2≤card (outside (verts P))) :
    2*(size (bipart G (outside (verts P)) (verts P))+countIn G (outside (verts P)))+
      3*(l-1) ≤ (2*p+2*l-1)*card (outside (verts P)) := by
  have hl := h.positive
  by_cases h' : l=1
  · subst l
    have hi := broad_inside G P 1
    have hb := bounded_edges (G:=G) (S:=broad G P 1) (p:=1) (fun _ hh => h.thin hh.1)
    have hx := h.broad_pay
    have ht := mass_le (A:=broad G P 1) (f:=valence G (verts P)) (d:=p)
      (fun _ hh => hmax _ hh.1)
    have hu := mass_le (A:=diff (outside (verts P)) (broad G P 1)) (f:=valence G (verts P))
      (d:=0) (fun _ hh => Nat.le_of_not_gt (fun he => hh.2 ⟨hh.1,he,Or.inl rfl⟩))
    have hv := Nat.mul_le_mul_left (card (diff (outside (verts P)) (broad G P 1))) h₁
    rw [mass_cut G (fun _ h h' => h h'),mass_diff _ hi,card_diff hi,
      show 2*p+2*1-1=2*p+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_comm p,Nat.add_mul _ _ p]
    simp only [Nat.mul_one,Nat.mul_zero] at hb hu hv hx
    omega
  have hx := h.edges (S:=outside (verts P)) (fun _ h => h) (by omega)
  have ht := cut_le G (X:=outside (verts P)) (Y:=verts P) (fun _ hy ha => hy ha) hmax
  have hv := Nat.mul_le_mul_left (l-2) hw
  rw [show 2*p+2*l-1=2*p+(l-2)+(l+1) by omega,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,
    Nat.mul_comm p]
  omega

end
end OddForest
