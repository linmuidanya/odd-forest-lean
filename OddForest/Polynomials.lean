import OddForest.LastDensity

/-! Division-free polynomial inequalities used in the transition comparisons. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n}


theorem sq_pos (x : Int) : 0 ≤ x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  rw [show x*x=(-x)*(-x) by grind only]
  exact Int.mul_nonneg (by omega) (by omega)

def quad (a b d x z : Int) := -a*x*x+b*x*z+d*z*z

theorem quad_between {a b d x u v r s : Int} (ha : 0≤a)
    (hr : 0<r) (hs : 0<s) (hl : u≤r*x) (hu : s*x≤v)
    (h₁ : 0<quad a b d u r) (h₂ : 0<quad a b d v s) :
    0<quad a b d x 1 := by
  have shift (m n : Int) :
      n*n*quad a b d x 1=quad a b d m n+
        a*((n*x-m)*(n*x-m))+(n*x-m)*n*(b-2*a*x) := by
    unfold quad
    grind only
  by_cases hd : 2*a*x≤b
  · have h := shift u r
    have hL := Int.mul_nonneg ha (sq_pos (r*x-u))
    have hR := Int.mul_nonneg (Int.mul_nonneg (show 0≤r*x-u by omega) (by omega : 0≤r))
      (show 0≤b-2*a*x by omega)
    have h₀ : 0 < r*r*quad a b d x 1 := by omega
    exact Int.pos_of_mul_pos_right h₀ (Int.mul_pos hr hr)
  have h := shift v s
  have hL := Int.mul_nonneg ha (sq_pos (s*x-v))
  have hR := Int.mul_nonneg (Int.mul_nonneg (show 0≤v-s*x by omega) (by omega : 0≤s))
    (show 0≤2*a*x-b by omega)
  rw [show (v-s*x)*s*(2*a*x-b)=(s*x-v)*s*(b-2*a*x) by grind only] at hR
  have h₀ : 0 < s*s*quad a b d x 1 := by omega
  exact Int.pos_of_mul_pos_right h₀ (Int.mul_pos hs hs)


syntax "ipositivity" : tactic
macro_rules
  | `(tactic| ipositivity) => `(tactic|
      first
      | assumption
      | exact Int.natCast_nonneg _
      | apply Int.add_pos_of_nonneg_of_pos <;> ipositivity
      | apply Int.add_nonneg <;> ipositivity
      | apply Int.mul_nonneg <;> ipositivity
      | apply Int.mul_pos <;> ipositivity
      | decide)


end
end OddForest
