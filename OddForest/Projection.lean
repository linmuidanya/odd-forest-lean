import OddForest.Positive

/-! Projection onto a disjoint neighbor set for a genuine five-vertex predecessor. A shared pair of neighbors can occur only at disjoint pairs of low vertices. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {l t : Nat} {A B I H : VSet n} {U : VSet n} {R : List Nat}


theorem two_positions (ha : 2≤card A) (hb : 2≤card B)
    (h : card (meet A B)≤1) (hu : card U≤1) :
    ∃ u v,A u ∧ B v ∧ ¬U u ∧ ¬U v ∧ u≠v := by
  have haveOne (T : VSet n) (hh : 2≤card T) : ∃ v,T v ∧ ¬U v := by
    apply Classical.byContradiction
    intro hc
    have hi : inside T U := fun x hx => Classical.byContradiction (fun hu => hc ⟨x,hx,hu⟩)
    have := cardMono hi
    omega
  obtain ⟨u,hu',hu₀⟩ := haveOne A ha
  obtain ⟨v,hv',hv₀⟩ := haveOne B hb
  by_cases hh : u=v
  · subst v
    have h₁ := card_union_meet A B
    have h₂ := card_meet (unionV A B) U
    have h₃ := cardMono (show inside (meet (unionV A B) U) U from fun _ h => h.2)
    obtain ⟨w,z,hw,hz,hn⟩ := twoIn (S:=diff (unionV A B) U) (by omega)
    have h₄ : ∃ x, diff (unionV A B) U x ∧ x≠u := by
      by_cases hw' : w=u
      · exact ⟨z,hz,hw' ▸ Ne.symm hn⟩
      exact ⟨w,hw,hw'⟩
    obtain ⟨r,⟨hr,hr'⟩,hne⟩ := h₄
    rcases hr with hr|hr
    · exact ⟨r,u,hr,hv',hr',hv₀,hne⟩
    exact ⟨u,r,hu',hr,hu₀,hr',Ne.symm hne⟩
  exact ⟨u,v,hu',hv',hu₀,hv₀,hh⟩

theorem five_links {u v : Fin n} (h₁ : joint G A x y u) (h₂ : joint G A y z v)
    (hx : ¬A x) (hy : ¬A y) (hz : ¬A z) (hxy : x≠y) (hyz : y≠z)
    (hxz : x≠z) (hne : u≠v) : pathOn G (allV n) [x,u,y,v,z] := by
  have hu := h₁.1.1
  have hv := h₂.1.1
  have h₃ := threePath h₂.1.2 (adjSym h₂.2.2) hyz
  have h₄ := pathPrepend h₃ rfl (adjSym h₁.2.2) trivial
    (by simp;grind)
  exact pathPrepend h₄ rfl h₁.1.2 trivial (by simp;grind)

def Projected (G : Graph n) (U A : VSet n) : Prop :=
  ∀ y, U y → ∀ x, U x → ∀ z, U z → x≠y → y≠z →
    2≤card (joint G A x y) → 2≤card (joint G A y z) → x=z

theorem HardCase.projection (h : HardCase F n) (hav : avoids c F) (hr : rep c G)
    (hc : size G=forcing F n) (hp : (5::R).Perm F)
    (hd : apart U A) (hv : ∀ v,U v → deg G v≤hubs F) : Projected G U A := by
  intro y hy x hx z hz hxy hyz h₁ h₂
  apply Classical.byContradiction
  intro hxz
  let V := verts [x,y,z]
  have hi : inside V U := by intro v h';simp [V,verts] at h';grind
  have hV : card V=3 := cardList (p:=[x,y,z]) (by simp [hxy,hxz,hyz])
  by_cases hh : 2≤card (meet (joint G A x y) (joint G A y z))
  · have hs := forbids_cut h.odd h.long (by have := h.many;omega) (Nat.le_of_lt h.host)
      (a:=2) (by decide) hp hav hr hc (h.prev 2 R (by decide) hp)
    obtain ⟨D,hD,he⟩ := take_card hh
    apply hs D V he hV (fun v hv h' => hd v (hi _ hv) (hD v h').1.1.1)
      (fun v hv' => hv v (hi _ hv'))
    intro v hv' w hw
    have hw' := hD w hw
    simp [V,verts] at hv'
    rcases hv' with rfl|rfl|rfl
    · exact hw'.1.1.2
    · exact hw'.1.2.2
    exact hw'.2.2.2
  obtain ⟨e,he⟩ := pairExists (Ne.symm hxz)
  obtain ⟨u,v,hu,hv',hu',hv₀,hne⟩ := two_positions h₁ h₂ (by omega) (excluded_le hr.1 A (c e))
  have h₃ : joint (EvenForest.discard c G [c e]) A x y u :=
    ⟨⟨hu.1.1,unexcluded hu.1.1 (hd x hx) hu' hu.1.2⟩,hu.2.1,
      unexcluded hu.2.1 (hd y hy) hu' hu.2.2⟩
  have h₄ : joint (EvenForest.discard c G [c e]) A y z v :=
    ⟨⟨hv'.1.1,unexcluded hv'.1.1 (hd y hy) hv₀ hv'.1.2⟩,hv'.2.1,
      unexcluded hv'.2.1 (hd z hz) hv₀ hv'.2.2⟩
  have h₅ := five_links h₃ h₄ (hd x hx) (hd y hy) (hd z hz) hxy hyz hxz hne
  apply h.no_chain hav hr hc (a:=2) hp (by decide) h₅ rfl (x:=x) (y:=z) rfl rfl
    (by rw [he];simp) hV _ (fun v hv' => hv v (hi _ hv'))
  intro w hw
  simp [V,verts] at hw ⊢
  grind

end
end OddForest
