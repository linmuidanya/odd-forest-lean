import OddForest.TripleInduction

/-! Three forbidden translates of a root with two exterior neighbours. The middle case uses one leaf on each of two complementary arcs. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a b x y : Fin n} {j k d : Nat} {U V : WalkList n}


theorem two_root_leaves (ha : doubled G P a) (hb : roots G P b) :
    ∃ x y, x∉P ∧ y∉P ∧ adj G a x ∧ adj G b y ∧ x≠y := by
  obtain ⟨y,hy,hby⟩ := root_dest hb
  obtain ⟨u,v,hu,hv,hau,hav,huv⟩ := twoAdj ha.2
  by_cases he : u=y
  · subst u;exact ⟨v,y,hv,hy,hav,hby,huv.symm⟩
  exact ⟨u,y,hu,hy,hau,hby,he⟩

theorem double_middle (hav : avoids c F) (hr : rep c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum) (ha : doubled G P a)
    (hk : k∈F) (hmin : 3≤k) (hmax : k+2≤F.sum) :
    ¬roots G P (step P a (k-1)) := by
  intro hb
  obtain ⟨x,y,hx,hy,hax,hby,hxy⟩ := two_root_leaves ha hb
  obtain ⟨U,V,h,hU,hV,hL,hu,_,hv,_⟩ :=
    two_arcs hp ha.1 (show 0<k-1 by omega) (by omega)
  have h1 := pathPrepend hU hu (adjSym hax) trivial
    (fun h' => hx (h.mem_iff.mp (List.mem_append_left _ h')))
  have h2 := pathPrepend hV hv (adjSym hby) trivial
    (fun h' => hy (h.mem_iff.mp (List.mem_append_right _ h')))
  have hD := (List.nodup_append.mp (h.symm.nodup hp.2.1)).2.2
  have hlen := h.length_eq
  rw [List.length_append] at hlen
  apply hav;apply repCopy hr
  apply two_pieces hk h1 h2 _ (by simp;omega) (by simp;omega)
  intro z hz hz'
  rcases List.mem_cons.mp hz with rfl|hz <;> rcases List.mem_cons.mp hz' with h'|hz'
  · contradiction
  · exact hx (h.mem_iff.mp (List.mem_append_right _ hz'))
  · exact hy (h.mem_iff.mp (List.mem_append_left _ (h' ▸ hz)))
  exact hD z hz z hz' rfl

theorem double_final (hav : avoids c F) (hr : rep c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum) (ha : doubled G P a)
    (hk : k∈F) (hmin : 3≤k) (hmax : k+3≤F.sum) :
    ¬roots G P (step P a (k+1)) := by
  intro hb
  obtain ⟨x,y,hx,hy,hax,hby,hxy⟩ := two_root_leaves ha hb
  obtain ⟨U,V,h,hU,hV,hL,_,_,hv,hv'⟩ :=
    arcs_from hp ha.1 (show 0<k by omega) (by omega)
  rw [step_add hp.2.1] at hv
  have h2 := attach_ends hV hv hv'
    (fun h' => hy (h.mem_iff.mp (List.mem_append_right _ h')))
    (fun h' => hx (h.mem_iff.mp (List.mem_append_right _ h'))) (adjSym hby) hax hxy.symm
  have hD := (List.nodup_append.mp (h.symm.nodup hp.2.1)).2.2
  have hlen := h.length_eq
  rw [List.length_append] at hlen
  apply hav;apply repCopy hr
  apply two_pieces hk hU h2 _ hL (by simp;omega)
  intro z hz hz'
  have hP := h.mem_iff.mp (List.mem_append_left _ hz)
  simp [verts] at hz'
  rcases hz' with rfl|hz'|rfl
  · contradiction
  · exact hD z hz z hz' rfl
  contradiction

theorem three_shifts (hav : avoids c F) (hr : rep c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum)
    (hk : 2*d+3∈F) (hmax : 2*d+6≤F.sum) (ha : doubled G P a) (hj : j≤2) :
    ¬roots G P (step P a (2*j+2*d)) := by
  rcases (by omega : j=0 ∨ j=1 ∨ j=2) with h|h|h
  · rw [show 2*j+2*d=2*d+3-3 by omega]
    exact double_forbidden hav hr hp hl ha hk (by omega) (by omega)
  · rw [show 2*j+2*d=2*d+3-1 by omega]
    exact double_middle hav hr hp hl ha hk (by omega) (by omega)
  rw [show 2*j+2*d=2*d+3+1 by omega]
  exact double_final hav hr hp hl ha hk (by omega) (by omega)

end
end OddForest
