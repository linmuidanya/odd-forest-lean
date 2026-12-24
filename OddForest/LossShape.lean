import OddForest.Window

/-! Realizing the two successor-loss comparisons over the integers. No division is used in the comparison with the transition. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {p k d r : Int} {x : Fin n}


def loss (k p : Int) := p*(k-p-1)

structure LossShape (k p d : Int) : Prop where
  pos : 2≤p
  spaced : 2*p≤k
  base : loss k p ≤ d
  gain : ∃ r, 2≤r ∧ r≤p ∧ (p-r)*(k-2*p) ≤ d-loss k p ∧
    (r=2 ∨ r*(p-1) ≤ d-loss k p)

theorem DoubleEnds.shape {p k : Nat} {I J : VSet n} (h : DoubleEnds G S I J k p)
    (hp : 2≤p) : LossShape k p (2*(missing G S:Int)) := by
  let j := card (diff I J)
  let r := max 2 j
  have hs := h.spaced
  have hc : card (meet I J)+j=p := h.overlap_count.1
  have hr : 2≤r ∧ r≤p := by unfold r; omega
  have hk := Int.natCast_sub (show 1≤k-p by omega)
  have hk' := Int.natCast_sub (show p≤k by omega)
  have hy := Int.natCast_sub (show 2*p≤k by omega)
  have hr' := Int.natCast_sub hr.2
  have h₀ := Int.ofNat_le.mpr (h.basic hp)
  have h₁ := Int.ofNat_le.mpr (h.loss_first hp (show card (diff I J)=j from rfl))
  change ((p*(k-p-1)+(p-r)*(k-2*p)+2*missing G (diff S I) : Nat):Int) ≤ _ at h₁
  simp only [Int.natCast_add, Int.natCast_mul,hk,hk',hy,hr',show ((2:Nat):Int)=2 by rfl,Int.natCast_one] at h₀ h₁
  refine ⟨by omega,by omega,by unfold loss;omega,r,by omega,by omega,by unfold loss;omega,?_⟩
  unfold loss
  by_cases h' : j≤2
  · left;unfold r;omega
  right
  have h₂ := Int.ofNat_le.mpr (h.loss_second hp (show card (diff I J)=j from rfl) (by omega))
  simp only [Int.natCast_add,Int.natCast_mul,hk,hk',Int.natCast_sub (show 1≤p by omega),
      show ((2:Nat):Int)=2 by rfl,Int.natCast_one] at h₂
  rw [show r=j by unfold r;omega]
  omega

theorem LossShape.low (h : LossShape k p d) (hp : 3≤p) (hk : 3*p≤k) :
    p*(p-1)≤2*(d-loss k p) := by
  obtain ⟨r,hr,hr',h₁,h₂⟩ := h.gain
  have hg := Int.mul_le_mul_of_nonneg_left (show p≤k-2*p by omega) (show 0≤p-r by omega)
  rcases h₂ with h₂|h₂
  · subst r;have := Int.mul_nonneg (show 0≤p-3 by omega) (show 0≤p by omega);grind only
  grind only

theorem LossShape.middle (h : LossShape k p d) (hk : k≤3*p) :
    (p-2)*(k-2*p)≤2*(d-loss k p) := by
  obtain ⟨r,hr,hr',h₁,h₂⟩ := h.gain
  have hs := h.spaced
  have h₀ := h.base
  rcases h₂ with h₂|h₂
  · subst r;omega
  by_cases h' : 2*r≤p+2
  · have := Int.mul_nonneg (show 0≤p+2-2*r by omega) (show 0≤k-2*p by omega);grind only
  have := Int.mul_nonneg (show 0≤p-2 by omega) (show 0≤3*p-k by omega)
  have := Int.mul_nonneg (show 0≤2*r-p-2 by omega) (show 0≤p-1 by omega)
  grind only

theorem LossShape.fourth (h : LossShape k p d) (hp : 3≤p) (hk : 4*p≤k) :
    (6*p+2)*(p-1) ≤ 9*(d-loss k p) := by
  obtain ⟨r,hr,hr',h₁,h₂⟩ := h.gain
  by_cases h' : 9*r<6*p+2
  · have := Int.mul_nonneg (show 0≤p-r by omega) (show 0≤k-4*p by omega)
    have := Int.mul_nonneg (show 0≤6*p+2-9*r by omega) (show 0≤2*p by omega)
    grind only
  have hy : r*(p-1) ≤ d-loss k p := h₂.resolve_left (by omega)
  have := Int.mul_nonneg (show 0≤9*r-6*p-2 by omega) (show 0≤p-1 by omega)
  grind only

theorem LossShape.bridge (h : LossShape k p d) (hc : 13≤k) :
    (3*k+4)*(p-1)≤18*(d-loss k p) ∨
      (18*p-3*k-4)*(k-2*p)≤18*(d-loss k p) := by
  obtain ⟨r,hr,hr',h₁,h₂⟩ := h.gain
  have hs := h.spaced
  by_cases h' : 3*k+4 ≤ 18*r
  · have hy : r*(p-1) ≤ d-loss k p := h₂.resolve_left (by omega)
    have := Int.mul_nonneg (show 0≤18*r-3*k-4 by omega) (show 0≤p-1 by omega)
    left;grind only
  have := Int.mul_nonneg (show 0≤3*k+4-18*r by omega) (show 0≤k-2*p by omega)
  right;grind only

end
end OddForest
