import OddForest.Budgets

/-! A common upper estimate on the zero of the difference between the clique and cover palettes. The estimate is tight for a forest of triples. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {k b q S₀ d : Nat}


theorem upper_transition (hb : 1≤b) (hq : q≤b+1) (hk : k=2*b+q) :
    chooseTwo k ≤ cover b (2*k-b) := by
  have h₁ := numerator_eq b q
  have h₂ := branch_identity (by omega : b≤2*k-b) q
  have h₃ := Nat.sub_add_cancel (by omega : b≤2*k)
  rw [←hk] at h₂
  have h₄ : 2*chooseTwo k+b*b+b+q=2*cover b (2*k-b)+q*q := by grind
  have h₅ := Nat.mul_le_mul_left q hq
  have h₆ := Nat.mul_le_mul_right b hq
  rw [Nat.mul_add,Nat.mul_one] at h₅
  rw [Nat.add_mul,Nat.one_mul] at h₆
  omega

theorem scaled_order (hb : 1≤b) (hq : q≤b+1) (hk : k=2*b+q)
    (hc : chooseTwo k+2≤S₀) (hl : cover b n+2≤S₀) (hd : d≤b) :
    d*n+d*b ≤ 2*d*k + (S₀-chooseTwo k-2) := by
  have h : d*n ≤ d*(2*k-b) + (S₀-chooseTwo k-2) := by
    by_cases h : n≤2*k-b
    · exact Nat.le_trans (Nat.mul_le_mul_left d h) (Nat.le_add_right ..)
    have hg := cover_growth (show 2*k-b≤n by omega) (show b≤2*k-b by omega)
    have ht := upper_transition hb hq hk
    have hd' := Nat.mul_le_mul_right (n-(2*k-b)) hd
    have hm := congrArg (d*·) (Nat.sub_add_cancel (show 2*k-b≤n by omega))
    rw [Nat.mul_add] at hm
    omega
  have hm := congrArg (d*·) (Nat.sub_add_cancel (show b≤2*k by omega))
  rw [Nat.mul_add,show d*(2*k)=2*d*k by grind] at hm
  omega

end
end OddForest
