import OddForest.Exterior

/-! Accounting for the retained order, with both transition inequalities on the actual host. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q t r w L u e y d a z : Int}


def twinNear (k p : Int) :=
  4*loss k p+4*(p-2)*(k-2*p)-(k-2*p)*(k-2*p)

def rate (b q t r a : Int) := b+t-r+2*(q-t)-a
def offset (b q t r a z : Int) := (2*(b+r)-rate b q t r a+a)*(q-t+2)-z
def orderCost (b q t r a z : Int) :=
  twinNear (2*b+t) (b+r)+4*needed (2*b+t) (q-t)-4*offset b q t r a z
def orderMargin (b q t r a z : Int) :=
  b*orderCost b q t r a z-2*rate b q t r a*twiceSpare b q (q-t)

structure RowCount (b q t r w L u e y d : Int) : Prop where
  many : 5≤q
  hubs : 2*q≤b+1
  start : 1≤r
  finish : 2*r≤t
  range : t+1≤q
  cycle : Window b q (q-t) w (2*b+t) y d
  charge : twinNear (2*b+t) (b+r)≤4*d
  short : 0≤u
  edge : e≤L*(q-t)
  balance : u+2*y≤L*(b+t-r)+(w-L)*(2*(b+r))+2*e
  parity : (b+t-r)%2=1 → L≤u
  split :
    (2*e≤(q-t)*w ∧ (q=t+1 → b≤2*q → t=2*r → 2*q-2≤L → 9≤u)) ∨
    (b+t-r≤u ∧ ((b+t-r)%2=1 → b+t-r+L≤u+1))

section
variable {x : Fin n} {l t : Nat}

theorem Frame.row_count (h : Frame F c G P x l t) :
    RowCount (hubs F) F.length t ((valence G (verts P) x:Int)-hubs F)
      (card (outside (verts P))) (card (shortRows G P x)) (shortLoss G P x)
      (countIn G (outside (verts P)))
      ((size (bipart G (outside (verts P)) (verts P)):Int)+countIn G (outside (verts P)))
      (2*(missing G (verts P):Int)) := by
  have hm := h.parameters
  have hp := h.positive
  have hl := h.pos
  have hr := h.spoke.reserve_card
  have hd := h.dim
  have hs := h.spoke.ends.spaced
  have ht : (F.length:Int)-t=l := by omega
  have hk : 2*(hubs F:Int)+t=P.length := by omega
  have hv : (hubs F:Int)+((valence G (verts P) x:Int)-hubs F)=valence G (verts P) x := by omega
  have hB : (hubs F:Int)+t-((valence G (verts P) x:Int)-hubs F)=
      card (reserveSide G P x) := by omega
  constructor
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [ht,hk]; exact h.window
  · rw [hk,hv]; exact h.twin.near
  · omega
  · rw [ht];simpa using Int.ofNat_le.mpr h.raise.peel
  · have h₀ := card_diff (high_inside G P x)
    have h₁ : (card (outside (verts P)):Int)-card (shortRows G P x)=card (tall G P x) := by
      unfold shortRows; omega
    rw [h₁,hB,hv]
    have h₂ := congrArg (fun a : Nat => (a:Int)) h.balance
    simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at h₂
    omega
  · rw [hB]
    intro hh
    have := parity_loss (G:=G) (P:=P) (x:=x) (by omega)
    omega
  rw [hB,ht]
  by_cases ha : ActiveExterior G P
  · left
    refine ⟨by simpa using Int.ofNat_le.mpr (h.all_active ha),?_⟩
    intro h₁ h₂ h₃ h₄
    have he : l=1 := by omega
    subst l
    have := h.active_bonus ha (by omega) (by omega) (by omega)
    omega
  right
  obtain ⟨h₁,h₂⟩ := inactive_loss ha x
  refine ⟨by omega,?_⟩
  intro he
  have := h₂ (by omega)
  omega

end

section
variable {t : Int}

theorem RowCount.cap (h : RowCount b q t r w L u e y d)
    (hs : w≤L+(q-t)+2) (ha : a=0 ∨ (a=q-t ∧ 2*e≤(q-t)*w)) (hu : z≤u) :
    2*y ≤ rate b q t r a*w+offset b q t r a z := by
  have h₀ := h.many
  have h₁ := h.hubs
  have h₂ := h.range
  have h₃ := h.start
  have h₄ := h.finish
  have h₅ := h.balance
  have h₆ := h.edge
  have h₇ := Int.mul_nonneg (show 0≤L+(q-t)+2-w by omega)
    (show 0≤2*(b+r)-rate b q t r a+a by unfold rate;omega)
  unfold rate at h₇
  unfold offset rate
  rcases ha with ha|⟨ha,_⟩ <;> subst a <;> grind only

theorem RowCount.reject (h : RowCount b q t r w L u e y d)
    (hs : w≤L+(q-t)+2) (ha : a=0 ∨ (a=q-t ∧ 2*e≤(q-t)*w)) (hu : z≤u) :
    orderMargin b q t r a z≤0 := by
  have h₀ := h.many
  have h₁ := h.hubs
  have h₂ := h.range
  have h₃ := h.start
  have h₄ := h.finish
  have h₅ := h.cycle.interpolate (by unfold rate;omega) (by unfold rate;omega) (h.cap hs ha hu)
  have h₆ := Int.mul_le_mul_of_nonneg_left h.charge (show 0≤b by omega)
  unfold orderMargin orderCost
  grind only

theorem RowCount.left (h : RowCount b q t r w L u e y d)
    (hs : w≤L+(q-t)+2) (ha : a=0 ∨ (a=q-t ∧ 2*e≤(q-t)*w)) (hu : z≤u)
    (hw : w≤2*q) :
    orderCost b q t r a z-8*rate b q t r a*q ≤0 := by
  have h₀ := h.many
  have h₁ := h.hubs
  have h₂ := h.range
  have h₃ := h.start
  have h₄ := h.finish
  have h₅ := h.cycle.clique
  have h₆ := h.charge
  have h₇ := Int.mul_le_mul_of_nonneg_left hw (show 0≤rate b q t r a by unfold rate;omega)
  have h₈ := h.cap hs ha hu
  unfold orderCost
  grind only
end

end
end OddForest
