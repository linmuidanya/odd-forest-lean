import OddForest.Shadow

/-! Numerical data for assignment, with the exact rebate on every host. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q t r m L β ψ E D C j a u v R ρ : Int}


structure HallBook (b q t r m L β ψ E D C : Int) : Prop where
  large : 5≤q
  order : 2*q≤b+1
  reach : t+1≤q
  lower : 1≤r
  upper : 2*r≤t
  room : b+q≤m
  rows : 0≤L
  rebate : 0≤β
  clique : b*(3*b+4*q-7)+q*(q-1)≤2*b*(m+L)+β
  charge : 0≤ψ
  account : 2*E-2*D=4+β+(b-2*q+t+r)*L+ψ
  other : 2*C+2*E=2*D+(t-r)*(2*m+5-(t-r))

theorem HallBook.simple (h : HallBook b q t r m L β ψ E D C) :
    2*b*(b+3*q-3)≤2*b*(m+L)+β := by
  have hb := h.order
  have hq := h.large
  have hs := h.clique
  have h₁ := Int.mul_nonneg (show 0≤q-5 by omega) (show 0≤q by omega)
  have h₂ := Int.mul_nonneg (show 0≤b-2*q+1 by omega) (show 0≤b-2 by omega)
  grind only

theorem HallBook.trade (h : HallBook b q t r m L β ψ E D C)
    (ha : 0≤a) (hu : a≤b-2*q+t+r) :
    a*(b+3*q-3-m)≤(b-2*q+t+r)*L+β := by
  have hq := h.large
  have hb := h.order
  have ht := h.reach
  have hr := h.upper
  have h₁ := Int.mul_le_mul_of_nonneg_right hu h.rows
  by_cases hm : b+3*q-3≤m+L
  · have h₂ := Int.mul_nonneg (show 0≤m+L-(b+3*q-3) by omega) ha
    have h₃ := h.rebate
    grind only
  have h₂ := Int.mul_nonneg (show 0≤b+3*q-3-m-L by omega) (show 0≤2*b-a by omega)
  have h₃ := h.simple
  grind only

theorem HallBook.min (h : HallBook b q t r m L β ψ E D C)
    (he : E≤(t-r)*u) (hd : m+3≤D+u) : 6≤u := by
  have hb := h.order
  have hq := h.large
  have ht := h.reach
  have hr := h.lower
  have hw := h.upper
  have h₁ := h.account
  have h₂ := h.charge
  have h₃ := h.trade (a:=2) (by omega) (by omega)
  apply Int.le_of_not_gt
  intro hu
  have h₄ := Int.mul_nonneg (show 0≤5-u by omega) (show 0≤t-r by omega)
  grind only

theorem HallBook.first (h : HallBook b q t r m L β ψ E D C)
    (hj : 1≤j) (hj' : j≤b-q) (ha : a=max 2 j) :
    2*(t-r)*(j+2)<a*(m-j+1)+4+β+(b-2*q+t+r)*L+ψ := by
  have hb := h.order
  have hq := h.large
  have ht := h.reach
  have hr := h.lower
  have hw := h.upper
  have hm := h.room
  have hψ := h.charge
  have hz : 0≤q-2-(t-r) := by omega
  have hap : 2≤a := by omega
  have haj : j≤a := by omega
  by_cases hs : a≤b-2*q+t+r
  · have hc := h.trade (a:=a) (by omega) hs
    have h₁ := Int.mul_nonneg (show 0≤b-q-j by omega) (show 0≤a by omega)
    have h₂ := Int.mul_nonneg hz (show 0≤j+2 by omega)
    have h₃ := Int.mul_nonneg (show 0≤a-2 by omega) (show 0≤q-2 by omega)
    have h₄ := Int.mul_nonneg (show 0≤a-j by omega) (show 0≤q-2 by omega)
    grind only
  have hc := h.trade (a:=2) (by omega) (by omega)
  have h₁ := Int.mul_nonneg (show 0≤m-(b+q) by omega) (show 0≤a-2 by omega)
  have h₂ := Int.mul_nonneg hz (show 0≤j+2 by omega)
  have h₃ := Int.mul_nonneg (show 0≤b-q-j by omega) (show 0≤a by omega)
  have h₄ := Int.mul_nonneg (show 0≤a-j by omega) (show 0≤q-2 by omega)
  grind only


theorem HallBook.last (h : HallBook b q t r m L β ψ E D C)
    (hj : 1≤j) (hj' : j≤b-q) :
    2*(t-r)*(2*(j+2)+(m-j+1)) <
      (b+j)*(m-j+1)+2*(4+β+(b-2*q+t+r)*L+ψ) := by
  have hb := h.order
  have hq := h.large
  have ht := h.reach
  have hr := h.lower
  have hw := h.upper
  have hm := h.room
  have hψ := h.charge
  have hz : 0≤q-2-(t-r) := by omega
  have hc := h.trade (a:=b-2*q+t+r) (by omega) (by omega)
  have h₀ := h.trade (a:=0) (by omega) (by omega)
  have ha : 0≤b+j-2*q+4 := by omega
  have he : (b+j-2*q+4)*(b+3*q-2-j) ≤
      (b+j-2*t+2*r)*(m-j+1)+2*((b-2*q+t+r)*L+β) := by
    by_cases hh : b+3*q-3≤m
    · have h₁ := Int.mul_nonneg ha (show 0≤m-(b+3*q-3) by omega)
      have h₂ := Int.mul_nonneg hz (show 0≤m-j+1 by omega)
      grind only
    have h₁ := Int.mul_nonneg (show 0≤2*(b-2*q+t+r)+2*(q-2-t+r)-(b+j-2*q+4) by omega)
      (show 0≤b+3*q-3-m by omega)
    have h₂ := Int.mul_nonneg hz (show 0≤(m-j+1)-(b+3*q-3-m) by omega)
    grind only
  have h₁ := Int.mul_nonneg (show 0≤b-q-j by omega) ha
  have h₂ := Int.mul_nonneg (show 0≤b-2*q+1 by omega) (show 0≤4*q-2 by omega)
  have h₃ := Int.mul_nonneg hz (show 0≤j+2 by omega)
  grind only

theorem HallBook.small (h : HallBook b q t r m L β ψ E D C)
    (hj : 1≤j) (hj' : j≤b-q) (hρ : 0≤ρ) (hρ' : 2*ρ≤m-j+1)
    (he : E≤(t-r)*(j+2+ρ))
    (hs : ρ*(b+j)+max 2 j*(m-j+1-2*ρ)≤2*D) : False := by
  have h₀ := h.account
  have h₁ := h.first hj hj' rfl
  have h₂ := h.last hj hj'
  by_cases hc : 2*(t-r)+2*max 2 j≤b+j
  · have hd := Int.mul_le_mul_of_nonneg_right hc hρ
    grind only
  have hd := Int.mul_nonneg (show 0≤2*(t-r)+2*max 2 j-(b+j) by omega)
    (show 0≤m-j+1-2*ρ by omega)
  grind only


section
variable {x : Fin n} {K : VSet n} {l t : Nat}

def surcharge (G : Graph n) (P : WalkList n) (x : Fin n) (l : Nat) : Int :=
  shortLoss G P x + 2*(card (shortRows G P x):Int)*l-2*countIn G (outside (verts P))

theorem Frame.book (h : Frame F c G P x l t)
    (hk : Chosen G (reserveSide G P x) (otherSide G P x) K)
    (hb : card (diff (reserveSide G P x) K)=hubs F) :
    HallBook (card (diff (reserveSide G P x) K)) F.length t
      ((valence G (verts P) x:Int)-hubs F) ((card (unionV K (otherSide G P x)):Int)-3)
      (card (shortRows G P x)) (rebate F n) (surcharge G P x l)
      (countIn G (unionV K (otherSide G P x)))
      (bill G (diff (reserveSide G P x) K) (unionV K (otherSide G P x)))
      (bill G (reserveSide G P x) (otherSide G P x)) := by
  have h₁ := h.ready hk hb
  have h₂ := h.parameters
  have h₃ := h.dim
  have h₄ := h.pos
  have h₅ := h.positive
  have h₆ := h.spoke.reserve_card
  have h₇ := h.spoke.ends.spaced
  have h₈ := h₁.room
  have h₉ := card_diff hk.sub
  have hr := hk.rejoin.trans h.rejoin
  have h₀ := h.rejoin_card hr hk.separate
  rw [hb]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,h.rebate_nonneg,?_,?_,?_,?_⟩
  · rw [show (card (unionV K (otherSide G P x)):Int)-3+card (shortRows G P x)=
      (n:Int)-hubs F-3 by omega]
    exact h.rebate_clique
  · have hp := Int.ofNat_le.mpr h.raise.peel
    rw [Int.natCast_mul] at hp
    unfold surcharge
    have : 0≤(shortLoss G P x:Int) := by omega
    grind only
  · have he := h.energy hr hk.separate hb
    have hu : (hubs F:Int)-2*F.length+t+((valence G (verts P) x:Int)-hubs F)+2*l=
        2*(hubs F:Int)-card (reserveSide G P x) := by omega
    unfold surcharge
    grind only
  have hu : (t:Int)-((valence G (verts P) x:Int)-hubs F)=card K := by omega
  rw [hu]
  have := hk.both
  grind only

end

end
end OddForest
