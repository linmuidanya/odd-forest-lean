import OddForest.Bank

/-! Additional charges when the deleted short rows are allowed as simultaneous candidates. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {B O H X K : VSet n} {x y z : Fin n} {b l t : Nat} {q Z : Nat} {U : VSet n} {a W u k j : Nat}


theorem Chosen.outer_cost (h : Chosen G B O K)
    (hi : inside U (unionV K O)) (hf : ∀ v, U v → a≤2*width G (diff B K) v) :
    card U*a≤2*bill G B O := by
  have hd : inside (diff U O) K := fun _ hv => (hi _ hv.1).resolve_right hv.2
  have h₁ := mass_ge (S:=diff U O) (p:=a) (f:=fun v => 2*width G (diff B K) v)
    (fun _ hv => hf _ hv.1)
  have h₂ := mass_ge (S:=meet U O) (p:=a) (f:=fun v => 2*width G B v)
    (fun v hv => Nat.le_trans (hf _ hv.1) (Nat.mul_le_mul_left _
      (width_mono G (fun _ hi => hi.1 : inside (diff B K) B) v)))
  rw [mass_scale] at h₁ h₂
  have h₃ := card_meet U O
  have hm : inside (meet U O) O := fun _ hv => hv.2
  have h₆ := sub_width G (fun _ hv hh => hh.2 hv : apart K (diff B K)) hd
  have h₇ := bill_sub G h.sub
  have h₈ := sub_width G (fun v hx hh => h.apartBO v hh hx : apart O B) hm
  have hc : card U*a=card (meet U O)*a+card (diff U O)*a := by
    rw [← Nat.add_mul,←h₃]
  unfold bill at *
  omega

theorem Chosen.extra_cost (h : Chosen G B O K) (hs : Shadow G B O W)
    (hi : inside U (unionV K O)) (hu : u+2≤card O)
    (ha : u≤card U) (hw : 2*W≤card B)
    (hf : ∀ v, U v → a≤2*width G (diff B K) v) :
    (u:Int)*a+((card O:Int)-u)*W+((card U:Int)-u)*((a:Int)-card B)≤2*bill G B O := by
  by_cases he : card U+2≤card O
  · have h₁ := Int.ofNat_le.mpr (h.shadow_cost hs hi he hf)
    simp only [Int.natCast_mul,Int.natCast_add,show ((2:Nat):Int)=2 by rfl,
      Int.natCast_sub (show card U≤card O by omega)] at h₁
    have h₂ := Int.mul_nonneg (show 0≤(card U:Int)-u by omega)
      (show 0≤(card B:Int)-W by omega)
    grind only
  have h₁ := Int.ofNat_le.mpr (h.outer_cost hi hf)
  rw [Int.natCast_mul,Int.natCast_mul] at h₁
  have h₂ := Int.mul_nonneg (show 0≤(card U:Int)-u by omega)
    (show 0≤(card B:Int)-2*W by omega)
  have h₃ := Int.mul_nonneg (show 0≤2*((card U:Int)-u)-((card O:Int)-u) by omega)
    (show 0≤(W:Int) by omega)
  grind only

theorem Frame.row_guard (h : Frame F c G P x l t) (hi : inside K (reserveSide G P x))
    (hd : card (diff (reserveSide G P x) K)=hubs F)
    (hy : shortRows G P x y) (hz : a≤2*width G (diff (reserveSide G P x) K) y) :
    a ≤ card (reserveSide G P x)+spare G P (card (reserveSide G P x)) y := by
  have h₁ := h.positive
  have h₂ := h.spoke.reserve_card
  have h₃ := h.dim
  have h₄ := width_sum G (diff (reserveSide G P x) K) y
  have h₅ := card_diff hi
  have h₆ := valence_le G K y
  have h₇ := valence_add G hi y
  have ht : valence G (verts P) y ≤
      valence G (diff (reserveSide G P x) K) y+card K := by
    by_cases hg : P.length+1<2*valence G (verts P) x+valence G (verts P) y
    · have := h.spoke.reserve_degree hy.1 hg
      omega
    omega
  unfold spare
  omega


structure Recruits (G : Graph n) (H X S : VSet n) (q Z : Nat) (t r β ψ C : Int) : Prop
    extends Bank G H X q Z t r (card S) β ψ C where
  split : apart S (unionV H X)
  off : ∀ U a, inside U S → (∀ v,U v → a≤2*width G H v) →
    (card U:Int)*((a:Int)-(card H+Z:Nat))≤ψ
  gain : ∀ A a u, inside A X → u+Z+2≤card X → u≤card A →
    (∀ v,A v → a≤2*width G H v) →
      (u:Int)*a+((card X:Int)-Z-u)*(t-2*r)+
        ((card A:Int)-u)*((a:Int)-(card H+Z:Nat))≤2*C

theorem Frame.recruits (h : Frame F c G P x l t)
    (hk : Chosen G (reserveSide G P x) (otherSide G P x) K)
    (hb : card (diff (reserveSide G P x) K)=hubs F) :
    Recruits G (diff (reserveSide G P x) K) (unionV K (otherSide G P x)) (shortRows G P x)
      F.length (card K) t ((valence G (verts P) x:Int)-hubs F) (rebate F n)
      (surcharge G P x l) (bill G (reserveSide G P x) (otherSide G P x)) := by
  have h₁ := h.spoke.reserve_card
  have h₂ := card_diff hk.sub
  have h₃ := h.dim
  have h₄ := h.spoke.ends.spaced
  have h₅ := h.positive
  have h₆ := h.parameters
  refine ⟨h.bank hk hb,?_,?_,?_⟩
  · rw [hk.rejoin,h.rejoin]
    exact fun _ hv hw => hw.elim hv.1 hv.2
  · intro U a hu hm
    have he := mass_ge (S:=U) (p:=a) (f:=fun v => card (reserveSide G P x)+
      spare G P (card (reserveSide G P x)) v)
      (fun v hv => h.row_guard hk.sub hb (hu v hv) (hm v hv))
    rw [mass_add (g:=fun _ => card (reserveSide G P x))
      (h:=spare G P (card (reserveSide G P x))) (fun _ _ => rfl),mass_const] at he
    have he' := Int.ofNat_le.mpr he
    have hc := Int.ofNat_le.mpr h.raise.peel
    have hi := Int.ofNat_le.mpr (mass_mono (spare G P (card (reserveSide G P x))) hu)
    simp only [Int.natCast_mul,Int.natCast_add] at he' hc ⊢
    have hB : (card (reserveSide G P x):Int)=card (diff (reserveSide G P x) K)+(card K:Int) := by omega
    rw [←hB]
    unfold surcharge shortLoss
    grind only
  intro A a u hi hc hu hf
  have hm := card_union (fun v hv => hk.apartBO v (hk.sub v hv) :
    apart K (otherSide G P x))
  have he := hk.extra_cost h.shadow hi (u:=u) (by omega) hu (by omega) hf
  rw [show (card (unionV K (otherSide G P x)):Int)-card K-u =
        (card (otherSide G P x):Int)-u by omega,
      show (t:Int)-2*((valence G (verts P) x:Int)-hubs F)=
        ((P.length-2*valence G (verts P) x:Nat):Int) by omega,
      show card (diff (reserveSide G P x) K)+card K=card (reserveSide G P x) by omega]
  exact he

end
end OddForest
