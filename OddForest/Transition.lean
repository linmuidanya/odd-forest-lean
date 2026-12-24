import OddForest.Basic
/-! Integral form of the crossover and of the corrected minimization in Lemma 2.1.
All subtractions are in Nat, with cancellation justified on the advertised domain. -/
namespace OddForest
open EvenForest
variable {n b q : Nat} {F : List Nat}

def numerator (b q : Nat) := 2*chooseTwo (2*b+q) + 2*chooseTwo (b+1)
def lastClique (b q : Nat) := numerator b q / (2*b)
def firstLinear (b q : Nat) := lastClique b q + 1

theorem numerator_eq (b q : Nat) :
    numerator b q + b + q = 5*b*b + 4*b*q + q*q := by
  have h₁ := twiceChoose (2*b+q)
  have h₂ := twiceChoose (b+1)
  unfold numerator
  grind

theorem branch_identity (h : b ≤ n) (q : Nat) :
    2*cover b n + numerator b q = 2*chooseTwo (2*b+q) + n*(2*b) := by
  have h₁ := cover_count h
  unfold numerator
  grind

theorem plateau_iff (hb : 0 < b) (h : b ≤ n) (q : Nat) :
    cover b n ≤ chooseTwo (2*b+q) ↔ n ≤ lastClique b q := by
  unfold lastClique
  rw [Nat.le_div_iff_mul_le (by omega)]
  have := branch_identity h q
  omega

theorem linear_iff (hb : 0 < b) (h : b ≤ n) (q : Nat) :
    chooseTwo (2*b+q) < cover b n ↔ firstLinear b q ≤ n := by
  unfold firstLinear
  have := plateau_iff hb h q
  omega

theorem tie_iff (h : b ≤ n) (q : Nat) :
    cover b n = chooseTwo (2*b+q) ↔ n*(2*b) = numerator b q := by
  have := branch_identity h q
  omega

theorem plateau_value (hf : IsOddLinearForest F) (hn : F.sum ≤ n)
    (he : n ≤ lastClique (hubs F) F.length) :
    target F n = chooseTwo (F.sum-2) + 1 := by
  have := hf.order
  have h := (plateau_iff hf.pos (by omega : hubs F ≤ n) F.length).mpr he
  rw [target,show F.sum - 2 = 2*hubs F + F.length by omega, Nat.max_eq_left h]

theorem linear_value (hf : IsOddLinearForest F) (hn : F.sum ≤ n)
    (he : firstLinear (hubs F) F.length ≤ n) :
    target F n = cover (hubs F) n + 1 := by
  have := hf.order
  have h := (linear_iff hf.pos (by omega : hubs F ≤ n) F.length).mpr he
  rw [target,show F.sum - 2 = 2*hubs F + F.length by omega,Nat.max_eq_right (Nat.le_of_lt h)]

/-- Twice the larger palette, compared with the two lines. The double
interpolation bound uses weights 1/5 and 4/5, cancelling the slope exactly. -/
theorem minimum_bound (h : b ≤ n) (q S : Nat)
    (hc : chooseTwo (2*b+q)+2 ≤ S) (hl : cover b n+2 ≤ S) :
    8*b*n + 4*b*q + 2*b + q*q + 20 ≤ 10*S + 8*b + q := by
  have h₁ := twiceChoose (2*b+q)
  have h₂ := twiceChoose (b+1)
  have h₃ := cover_count h
  have a : (2*b+q)*(2*b+q)=4*(b*b)+4*(b*q)+q*q := by grind
  have a' : (b+1)*(b+1) = b*b+2*b+1 := by grind
  rw [a] at h₁
  rw [a'] at h₂
  rw [show 8*b*n=8*(b*n) by grind,show 4*b*q=4*(b*q) by grind]
  omega

theorem strict_density (hf : IsOddLinearForest F) (hn : F.sum ≤ n) :
    8*hubs F*(n-1) < 10*forcing F n := by
  have h := hf.order
  have hq := hf.1
  have hp := minimum_bound (by omega : hubs F ≤ n) F.length (forcing F n)
    (by unfold forcing target;rw [show F.sum - 2 = 2*hubs F + F.length by omega]; omega)
    (by unfold forcing target;omega)
  have hqq := Nat.le_mul_of_pos_left F.length (show 0 < F.length by omega)
  have ha : 0 < forcing F n := Nat.zero_lt_succ _
  rw [Nat.mul_sub,Nat.mul_one]
  omega

end OddForest
