import OddForest.Four

/-! A second set of independent vertices inside the complement of the successors. Both charges use the original, unmodified representative. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {A I J : VSet n} {k p d : Int}


theorem quiet_cost (hi : inside I S) (hq : quiet G I) :
    card I*(card I-1)≤2*missing G S := by
  apply Nat.le_trans _ (omit_part G hi)
  apply mass_ge
  intro x hx
  have := card_diff hi
  have := valence_quiet hi hq hx
  unfold omitted
  omega

structure TwinLoss (k p d : Int) : Prop where
  pos : 2≤p
  spaced : 2*p≤k
  base : loss k p≤d
  gain : (p-2)*(k-2*p)≤d-loss k p ∨
    ∃ j, 2≤j ∧ j≤p ∧ (p-j)*(k-2*p)+j*(j-1)≤d-loss k p

theorem DoubleEnds.twin {k p : Nat} (h : DoubleEnds G S I J k p) (hp : 2≤p) :
    TwinLoss k p (2*(missing G S : Int)) := by
  have hk := h.spaced
  have hs := h.shape hp
  refine ⟨hs.pos,hs.spaced,hs.base,?_⟩
  let j := card (diff J I)
  have hj : card (diff I J)=j := h.overlap_count.2.symm
  have hj' : j≤p := by have := h.overlap_count.1;omega
  have hi : inside (diff J I) (diff S I) := fun _ hz => ⟨h.backward.included _ hz.1,hz.2⟩
  have hq : quiet G (diff J I) := fun _ hx _ hy => h.backward.quiet _ hx.1 _ hy.1
  have h₁ := h.loss_first hp hj
  have h₂ : j*(j-1)≤2*missing G (diff S I) := quiet_cost hi hq
  unfold loss
  by_cases hr : j≤2
  · left
    rw [Nat.max_eq_left hr] at h₁
    have ht := Int.ofNat_le.mpr h₁
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (show 1≤k-p by omega),
      Int.natCast_sub (show p≤k by omega),Int.natCast_sub hp,Int.natCast_sub hk,
      Int.natCast_one,show ((2:Nat):Int)=2 by rfl] at ht
    omega
  right
  refine ⟨j,by omega,by omega,?_⟩
  rw [Nat.max_eq_right (by omega : 2≤j)] at h₁
  have ht := Int.ofNat_le.mpr (show p*(k-p-1)+(p-j)*(k-2*p)+j*(j-1)≤
      2*missing G S by omega)
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (show 1≤k-p by omega),
      Int.natCast_sub (show p≤k by omega),Int.natCast_sub hj',Int.natCast_sub hk,
      Int.natCast_sub (show 1≤j by omega),Int.natCast_one,show ((2:Nat):Int)=2 by rfl] at ht
  omega

theorem TwinLoss.early (h : TwinLoss k p d) (he : 4*p≤k) : p*(k-2)-2≤d := by
  have hp := h.pos
  rcases h.gain with hg|⟨j,hj,hj',hg⟩
  · have := Int.mul_nonneg (show 0≤p-2 by omega) (show 0≤k-4*p by omega)
    have h₁ := Int.mul_nonneg (show 0≤p-2 by omega) (show 0≤p-1 by omega)
    unfold loss at hg
    grind only
  have := Int.mul_nonneg (show 0≤p-j by omega) (show 0≤k-3*p-j+1 by omega)
  unfold loss at hg
  grind only

def twinBound (k p : Int) :=
  4*loss k p+4*p*(k-2*p)-(k-2*p+1)*(k-2*p+1)-8

theorem TwinLoss.late (h : TwinLoss k p d) : twinBound k p≤4*d := by
  unfold twinBound
  rcases h.gain with hg|⟨j,_,_,hg⟩
  · have := sq_pos (k-2*p-3);grind only
  have := sq_pos (2*j-(k-2*p+1));grind only

theorem TwinLoss.near (h : TwinLoss k p d) :
    4*loss k p+4*(p-2)*(k-2*p)-(k-2*p)*(k-2*p)≤4*d := by
  have hs := h.spaced
  rcases h.gain with hg|⟨j,hj,hj',hg⟩
  · have := sq_pos (k-2*p);grind only
  by_cases h₀ : k=2*p
  · rw [show k-2*p=0 by omega]
    have := h.base;grind only
  have := sq_pos (2*j-(k-2*p+1))
  have h₁ : 1≤k-2*p := by omega
  grind only

end
end OddForest
