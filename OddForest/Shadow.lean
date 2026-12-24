import OddForest.Seeds

/-! Charging omitted spokes outside the forbidden rows, keeping both successor ends. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {B O H X K : VSet n} {x y z : Fin n} {b l t : Nat} {q Z : Nat} {U : VSet n} {W a k : Nat}


theorem bill_sub (G : Graph n) (hi : inside K B) :
    bill G (diff B K) K+missing G K=missing G B := by
  have hd : apart (diff B K) K := fun _ h => h.2
  have hc := bill_count G hd
  rw [show unionV (diff B K) K=B from by
    funext x;have := hi x;simp only [unionV,diff];grind] at hc
  have hu := card_diff hi
  have hh := twiceChoose (card (diff B K))
  have hk := twiceChoose (card K)
  have hb := twiceChoose (card B)
  have hm : chooseTwo (card K)+chooseTwo (card (diff B K))+card K*card (diff B K)=chooseTwo (card B) := by
    grind only
  have := countIn_bound G K
  have := countIn_bound G B
  unfold missing
  omega

theorem Frame.other_pair (h : Frame F c G P x l t) (hy : otherSide G P x y)
    (hz : otherSide G P x z) (hne : y≠z) :
    valence G (reserveSide G P x) y+valence G (reserveSide G P x) z≤P.length := by
  have hi : inside (reserveSide G P x) (verts P) := fun _ h => h.1
  have hb := h.spoke.reserve_card
  have hs := h.spoke.ends.spaced
  have h₁ := valence_mono G hi y
  have h₂ := valence_mono G hi z
  have h₃ := valence_le G (reserveSide G P x) y
  have h₄ := valence_le G (reserveSide G P x) z
  have ht := h.spoke.best P h.spoke.longest.1 rfl
  rcases hy with hy|hy
  · rcases hz with hz|hz
    · have := h.spoke.ends.forward.pair _ hy _ hz hne
      omega
    have := ht _ hz.1
    omega
  have := ht _ hy.1
  omega

def Shadow (G : Graph n) (B O : VSet n) (W : Nat) : Prop :=
  ∀ U, inside U O → 2≤card U → card U*W≤2*mass U (width G B)

theorem Frame.shadow (h : Frame F c G P x l t) :
    Shadow G (reserveSide G P x) (otherSide G P x)
      (P.length-2*valence G (verts P) x) := by
  intro U hi hu
  have hm := mass_pair (A:=U) (f:=valence G (reserveSide G P x))
    (fun u hv v hw => h.other_pair (hi u hv) (hi v hw)) hu
  have hc := mass_complement (A:=U)
    (f:=width G (reserveSide G P x)) (g:=valence G (reserveSide G P x))
    (fun y _ => width_sum _ _ y)
  have hh : P.length+(P.length-2*valence G (verts P) x)=2*card (reserveSide G P x) := by
    have := h.spoke.reserve_card
    have := h.spoke.ends.spaced
    omega
  have : card U*P.length+card U*(P.length-2*valence G (verts P) x)=
      2*(card U*card (reserveSide G P x)) := by
    rw [← Nat.mul_add,hh]
    grind only
  omega

theorem width_mono (G : Graph n) (hi : inside S T) (v : Fin n) :
    width G S v≤width G T v := cardMono (fun _ h => ⟨hi _ h.1,h.2⟩)

theorem Chosen.shadow_cost (h : Chosen G B O K) (hs : Shadow G B O W)
    (hi : inside U (unionV K O)) (hu : card U+2≤card O)
    (hf : ∀ v, U v → a≤2*width G (diff B K) v) :
    card U*a+(card O-card U)*W≤2*bill G B O := by
  have hd : inside (diff U O) K := fun _ hv => (hi _ hv.1).resolve_right hv.2
  have h₁ := mass_ge (S:=diff U O) (p:=a) (f:=fun v => 2*width G (diff B K) v)
    (fun _ hv => hf _ hv.1)
  have h₂ := mass_ge (S:=meet U O) (p:=a) (f:=fun v => 2*width G B v)
    (fun v hv => Nat.le_trans (hf _ hv.1) (Nat.mul_le_mul_left _
      (width_mono G (fun _ hi => hi.1 : inside (diff B K) B) v)))
  rw [mass_scale] at h₁ h₂
  have h₃ := card_meet U O
  have hm : inside (meet U O) O := fun _ hv => hv.2
  have h₄ := card_diff hm
  have h₅ := hs _ (fun _ hx => hx.1 : inside (diff O (meet U O)) O) (by omega)
  have h₆ := sub_width G (fun _ hv hh => hh.2 hv : apart K (diff B K)) hd
  have h₇ := bill_sub G h.sub
  have h₈ := mass_width G (fun v hx hh => h.apartBO v hh hx : apart O B)
  rw [mass_diff _ hm] at h₈
  have h₉ := Nat.mul_le_mul_right W (show card O-card U≤card (diff O (meet U O)) by omega)
  have hc : card U*a=card (meet U O)*a+card (diff U O)*a := by
    rw [← Nat.add_mul,←h₃]
  unfold bill at *
  omega

end
end OddForest
