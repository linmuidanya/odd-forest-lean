import OddForest.Transition

/-! Integer comparisons needed for the short-cycle exclusion. -/
namespace OddForest
open EvenForest
variable {n b q k c l S u d v : Nat}

theorem prod_cross {a b c d : Nat} (ha : a ≤ b) (hc : c ≤ d) :
    a*d+b*c ≤ a*c+b*d := by
  have := Nat.sub_add_cancel ha
  have := Nat.sub_add_cancel hc
  have e : a*d+b*c+(b-a)*(d-c) = a*c+b*d := by grind
  omega

theorem choose_mono {a b : Nat} (h : a ≤ b) :
    chooseTwo a ≤ chooseTwo b := by
  unfold chooseTwo
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- Compare a line of slope u/2 at the common upper estimate
(5b+5q-2)/2 for the zero of the two-branch difference. -/
theorem compare_at_cut (hb : b ≤ n) (hq : 2 ≤ q) (hqb : q ≤ b)
    (hk : k = 2*b+q) (hcl : c+l = k)
    (h₁ : chooseTwo k+2 ≤ S) (h₂ : cover b n+2 ≤ S)
    (hu : u ≤ 2*b)
    (hm : 4*chooseTwo c + u*(b+3*q+2*l) < 4*chooseTwo k + 8 + 2*u + 2*d) :
    2*chooseTwo c + u*(n-c) < 2*S + d := by
  by_cases hcn : c ≤ n
  · have hcn' := Nat.sub_add_cancel hcn
    have hcl' : 2*c+(b+3*q+2*l) = 5*b+5*q := by omega
    have eu : 2*(u*(n-c)) + u*(5*b+5*q)+2*u =
        u*(2*n+2) + u*(b+3*q+2*l) := by grind
    by_cases h : 2*n+2 ≤ 5*b+5*q
    · have := Nat.mul_le_mul_left u h
      omega
    have ha : 2*chooseTwo k + b*(2*n+2) ≤ 2*cover b n + b*(5*b+5*q) := by
      have hmax := prod_cross hqb (by omega : 1 ≤ q)
      rw [Nat.mul_one,Nat.mul_one] at hmax
      have ha := numerator_eq b q
      have hz := branch_identity hb q
      rw [← hk] at hz
      grind
    have hh : u*(2*n+2) + 2*(b*(5*b+5*q)) ≤ 2*(b*(2*n+2)) + u*(5*b+5*q) := by
      have ht := prod_cross hu (by omega : 5*b+5*q ≤ 2*n+2)
      rw [Nat.mul_assoc 2 b, Nat.mul_assoc 2 b] at ht
      omega
    omega
  · have ht := choose_mono (by omega : c ≤ k)
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ c), Nat.mul_zero]
    omega

theorem short_margin (hqb : q ≤ b) (hl : 1 ≤ l) (he : 5*l < 7*b) :
    4*l*l+4*l+2*b+6*q < 7*b*l+q*l+12 := by
  by_cases h : l ≤ 6
  · have hbl : b*l+6*q ≤ q*l+6*b := by
      have heq := prod_cross hqb h
      rw [Nat.mul_comm q 6,Nat.mul_comm b 6,Nat.add_comm] at heq
      exact heq
    have hpoly : 60*l < 12*l*l+76 := by
      by_cases hl' : 5 ≤ 2*l
      · have := Nat.sub_add_cancel hl'
        have : 60*l + 3*((2*l-5)*(2*l-5)) = 12*l*l+75 := by grind
        omega
      have := Nat.sub_add_cancel (by omega : 2*l ≤ 5)
      have : 60*l + 3*((5-2*l)*(5-2*l)) = 12*l*l+75 := by grind
      omega
    have hh := prod_cross (by omega : 1 ≤ l) (by omega : 5*l+1 ≤ 7*b)
    rw [Nat.one_mul,Nat.one_mul,show l*(5*l+1)=5*(l*l)+l by grind,
      show l*(7*b)=7*(b*l) by grind] at hh
    rw [show 12*l*l = 12*(l*l) by grind] at hpoly
    rw [show 4*l*l=4*(l*l) by grind,show 7*b*l=7*(b*l) by grind]
    omega
  have h₁ := Nat.mul_le_mul_left q (by omega : 6 ≤ l)
  have h₂ := Nat.mul_le_mul_left l (by omega : 6 ≤ l)
  have h₃ := prod_cross (by omega : 2 ≤ 7*l) (by omega : 5*l+1 ≤ 7*b)
  rw [show 7*l*(5*l+1)=35*(l*l)+7*l by grind,
    show 7*l*(7*b)=49*(b*l) by grind] at h₃
  rw [Nat.mul_comm q 6] at h₁
  rw [Nat.mul_comm l 6] at h₂
  rw [show 4*l*l=4*(l*l) by grind,show 7*b*l=7*(b*l) by grind]
  omega

theorem short_clique (hb : b ≤ n) (hq : 2 ≤ q) (hqb : q ≤ b)
    (hk : k = 2*b+q) (hcl : c+l = k)
    (h₁ : chooseTwo k+2 ≤ S) (h₂ : cover b n+2 ≤ S)
    (hl : 1 ≤ l) (he : 5*l < 7*b) :
    2*chooseTwo c + (l+2)*(n-c) < 2*S := by
  apply compare_at_cut (d:=0) hb hq hqb hk hcl h₁ h₂ (by omega)
  have ht := short_margin hqb hl he
  have h₃ := twiceChoose c
  have h₄ := twiceChoose k
  have key : 4*chooseTwo c + (l+2)*(b+3*q+2*l) + (7*b*l + q*l + 12)
       = 4*chooseTwo k +8+2*(l+2) + (4*l*l + 4*l + 2*b+6*q) := by grind
  omega

theorem short_single (hb : b ≤ n) (hq : 2 ≤ q) (hqb : q ≤ b)
    (hk : k = 2*b+q) (hcl : c+1 = k)
    (h₁ : chooseTwo k+2 ≤ S) (h₂ : cover b n+2 ≤ S) :
    2*chooseTwo c + 4*(n-c) < 2*S + 2*(c-3) := by
  apply compare_at_cut hb hq hqb hk hcl h₁ h₂ (by omega)
  have h₃ := twiceChoose c
  have h₄ := twiceChoose k
  have h₅ := Nat.sub_add_cancel (by omega : 3 ≤ c)
  have key : chooseTwo k = chooseTwo c + c := by rw [←hcl,nextChoose]
  omega

theorem cover_mono {a : Nat} (ha : a ≤ b) (hb : b ≤ n) :
    cover a n ≤ cover b n := by
  have hl : 2*chooseTwo (b+1)+a*a+a = 2*chooseTwo (a+1)+b*b+b := by
    have := twiceChoose (b+1)
    have := twiceChoose (a+1)
    grind
  have hd := prod_cross ha hb
  have he := cover_count (by omega : a ≤ n)
  have hf := cover_count hb
  by_cases h : a = b
  · subst a; exact Nat.le_refl _
  have h' := prod_cross ha (by omega : a+1 ≤ n)
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_comm b a] at h'
  omega

theorem cover_growth (hv : v ≤ n) (hb : b ≤ v) :
    cover b n = cover b v + b*(n-v) := by
  have h₁ := cover_count hb
  have h₂ := cover_count (by omega : b ≤ n)
  have h := Nat.mul_le_mul_left b hv
  rw [Nat.mul_sub]
  omega

theorem second_end (hc : c ≤ 2*b+1) (hb : b ≤ v) (hv : c < v) :
    h v (c+1) ((c+1-1)/2) ≤ cover b v + 1 := by
  let z := c/2
  have hz : z ≤ b := by unfold z;omega
  have ho := cover_mono hz hb
  have ht := cover_count (by omega : z ≤ v)
  have h1 := twiceChoose (z+1)
  have hn : z*z+z = 2*chooseTwo (z+1) := by grind
  have hk : c=2*z ∨ c=2*z+1 := by unfold z;omega
  rw [Nat.add_sub_cancel]
  change h v (c+1) z ≤ cover b v + 1
  unfold h
  have he : v+z-(c+1)+(c+1) = v+z := Nat.sub_add_cancel (by omega)
  have hm := congrArg (z * ·) he
  rw [Nat.mul_add,Nat.mul_add z v] at hm
  rcases hk with h|h
  · rw [show c+1-z = z+1 by omega]
    rw [h]
    rw [h, show z*(2*z+1) = 2*(z*z)+z by grind] at hm
    omega
  rw [show c+1-z = z+1+1 by omega, nextChoose]
  rw [h]
  rw [h,show z*(2*z+1+1)=2*(z*z)+2*z by grind] at hm
  omega

theorem first_end (hc : 4 ≤ c) (hv : c < v) :
    h v (c+1) 2 + (c-3) = chooseTwo c + 2*(v-c) := by
  have hh := nextChoose (c-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at hh
  unfold h
  rw [show c+1-2 = c-1 by omega]
  omega

end OddForest
