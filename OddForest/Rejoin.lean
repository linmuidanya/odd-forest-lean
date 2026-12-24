import OddForest.Selection

/-! Exact cost of every cut retained after deleting the short rows. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {B O H X K : VSet n} {x y z : Fin n} {b l t : Nat}


def bill (G : Graph n) (H X : VSet n) := missing G H + cutMiss G H X

theorem bill_count (G : Graph n) (h : apart H X) :
    bill G H X + countIn G (unionV H X) =
      chooseTwo (card H) + card X*card H + countIn G X := by
  have hh := split_pairs G (S:=unionV H X) (fun _ hv => Or.inr hv : inside X (unionV H X))
  rw [show diff (unionV H X) X=H by
    funext v
    have := h v
    simp only [diff,unionV]
    grind] at hh
  have hm := Nat.sub_add_cancel (countIn_bound G H)
  have hc := cutMiss_eq G (fun v hv hv' => h v hv' hv : apart X H)
  unfold bill missing
  omega

def otherSide (G : Graph n) (P : WalkList n) (x : Fin n) :=
  unionV (side P (contacts G (verts P) x) 1) (tall G P x)

theorem Frame.other (h : Frame F c G P x l t) :
    apart (reserveSide G P x) (otherSide G P x) ∧ quiet G (otherSide G P x) := by
  have hi := h.spoke.ends.forward
  have hr := h.raise
  constructor
  · rintro v hv (hw|hw)
    · exact hv.2 hw
    · exact hw.1 hv.1
  rintro u (hu|hu) v (hv|hv) he
  · exact hi.quiet u hu v hv he
  · exact hr.off hv u ⟨hi.included _ hu,adjSym he⟩ hu
  · exact hr.off hu v ⟨hi.included _ hv,he⟩ hv
  exact hr.independent u hu v hv he

theorem Frame.rejoin (h : Frame F c G P x l t) :
    unionV (reserveSide G P x) (otherSide G P x)=unionV (verts P) (tall G P x) := by
  funext v
  have h₁ := h.spoke.ends.forward.included v
  unfold unionV reserveSide otherSide diff
  unfold unionV
  grind

theorem Chosen.separate (h : Chosen G B O K) :
    apart (diff B K) (unionV K O) :=
  fun _ hv hc => hc.elim hv.2 (h.apartBO _ hv.1)

theorem Chosen.rejoin (h : Chosen G B O K) :
    unionV (diff B K) (unionV K O)=unionV B O := by
  funext v
  have := h.sub v
  simp only [unionV,diff]
  grind

theorem Frame.select (h : Frame F c G P x l t) :
    ∃ K, Chosen G (reserveSide G P x) (otherSide G P x) K ∧
      card (diff (reserveSide G P x) K)=hubs F := by
  have := h.spoke.reserve_card
  have := h.spoke.ends.spaced
  have := h.dim
  exact chooseCut h.other.1 h.other.2 (by omega)

theorem Frame.rejoin_card (_h : Frame F c G P x l t)
    (hr : unionV H X=unionV (verts P) (tall G P x)) (hd : apart H X) :
    card H+card X+card (shortRows G P x)=n := by
  have hc := card_union hd
  rw [hr,card_union (fun _ hu hv => hv.1 hu)] at hc
  have h₁ := card_diff (high_inside G P x)
  have h₂ := cardOutside (verts P)
  unfold shortRows
  omega

theorem Frame.rejoin_count (h : Frame F c G P x l t) :
    2*countIn G (unionV (verts P) (tall G P x))+
      card (shortRows G P x)*card (reserveSide G P x)+2*countIn G (outside (verts P)) =
    2*forcing F n+shortLoss G P x := by
  have hd : apart (tall G P x) (verts P) := fun _ hv => hv.1
  have h₀ := split_pairs G (S:=unionV (verts P) (tall G P x))
    (fun _ hv => Or.inr hv : inside (tall G P x) (unionV (verts P) (tall G P x)))
  rw [show diff (unionV (verts P) (tall G P x)) (tall G P x)=verts P by
    funext v
    have := hd v
    simp only [unionV,diff]
    grind, mass_cut G hd] at h₀
  have hz : countIn G (tall G P x)=0 := by
    have hq := h.raise.independent
    have hl := covered_edges (G:=G) (S:=tall G P x) (A:=fun _ => False) (p:=0)
      (fun _ h => h.elim) (fun u hu v hv => hq u hu.1 v hv.1) (fun _ h => h.elim)
    omega
  have hc := cut_parts G (verts P)
  rw [repSize h.opt.repr,h.colors,mass_cut G (fun _ hv hv' => hv hv'),
    mass_diff _ (high_inside G P x)] at hc
  have h₁ := mass_spare (A:=shortRows G P x) (fun _ hy => low_degree hy)
  unfold shortLoss shortRows at *
  omega

end
end OddForest
