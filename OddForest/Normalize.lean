import OddForest.Obstacle

/-! Reduction of the exact two-palette budget to polynomial margins on a bounded interval. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q t r m L β ψ E D C j a u v R ρ : Int} {x y p d k : Int}


def updatedRows (b q m : Int) := max 0 (b+3*q-3-m)
def slotBonus (q x j : Int) := if 2*q-2≤j ∧ 0<x then q-5 else 0

def basicTest (b q x j p : Int) :=
  p*(b+3*q-2-x-j)+4+(b-q)*x-2*(q-2)*(j+2)
def outerTest (b q x j p : Int) :=
  p*(b+3*q-2-x-j)+4+(b-q)*x-(q-2)*(2*(b+3*q-3-x)-j+3)-(j+2-(q-2))
def extraTest (b q x j p : Int) :=
  outerTest b q x j p+(p-b-q)*x

theorem HallBook.extra (h : HallBook b q t r m L β ψ E D C)
    (ha : 0≤a) (ha' : a≤2*b) :
    a*(4*(b+3*q-3-m)+q-5)≤4*(a*L+β) := by
  have hq := h.large
  have hb := h.order
  have hc := h.clique
  have hβ := h.rebate
  have h₁ := Int.mul_nonneg (show 0≤b-2*q+1 by omega) (show 0≤2*b-q+1 by omega)
  by_cases ht : 4*(b+3*q-3-m)+q-5≤4*L
  · have := Int.mul_le_mul_of_nonneg_left ht ha
    grind only
  have h₂ := Int.mul_nonneg (show 0≤2*b-a by omega)
    (show 0≤4*(b+3*q-3-m)+q-5-4*L by omega)
  grind only

structure Trim (b q m x y j : Int) : Prop where
  pos : 0≤x
  cap : x≤2*q-3
  bonus : 0≤y
  bound : y≤q-5
  m0 : b+3*q-3-x≤m
  base : x=0 ∧ y=0 ∨ x=b+3*q-3-m
  large : y=0 ∨ 2*q-2≤j
  full : 2*q-2≤j → 0<x → y=q-5

theorem HallBook.trim (h : HallBook b q t r m L β ψ E D C) (j : Int) :
    Trim b q m (updatedRows b q m) (slotBonus q (updatedRows b q m) j) j := by
  have hq := h.large
  have hm := h.room
  unfold slotBonus updatedRows
  split <;> constructor <;> omega

theorem Trim.trade (hc : Trim b q m x y j) (h : HallBook b q t r m L β ψ E D C)
    (ha : 0≤a) (ha' : a≤2*b) :
    a*(4*x+y)≤4*(a*L+β) := by
  rcases hc.base with ⟨rfl,rfl⟩|rfl
  · have h₁ := Int.mul_nonneg ha h.rows
    have h₂ := h.rebate
    grind only
  have h₁ := h.extra ha ha'
  have h₂ := Int.mul_le_mul_of_nonneg_left hc.bound ha
  grind only

theorem Trim.reserve (hc : Trim b q m x y j) (h : HallBook b q t r m L β ψ E D C) :
    (b-q)*(4*x+y)≤4*((b-2*q+t+r)*L+β+ψ)+(q-1-t)*(4*x+y) := by
  have hq := h.large
  have hb := h.order
  have hu := h.reach
  have hl := h.lower
  have hr := h.upper
  have hψ := h.charge
  have h₁ := hc.trade h (a:=b-2*q+t+r) (by omega) (by omega)
  have h₂ := Int.mul_nonneg (show 0≤r-1 by omega)
    (show 0≤4*x+y by have := hc.pos;have := hc.bonus;omega)
  grind only


theorem Obstacle.big (ho : Obstacle b q t r m L β ψ j) (h : HallBook b q t r m L β ψ E D C) :
    b-q<j := by
  have hj := ho.low
  have hh := h.room
  have hq := h.large
  apply Int.lt_of_not_ge
  intro hu
  have h₁ := h.first (j:=j) (a:=j) (by omega) hu (by omega)
  have h₂ := ho.raw
  have h₃ := Int.mul_nonneg (show 0≤burden b q j-j by unfold burden;omega)
    (show 0≤m-j+1 by omega)
  grind only

theorem Trim.raw (hc : Trim b q m x y j) (h : HallBook b q t r m L β ψ E D C)
    (ho : Obstacle b q t r m L β ψ j) (hp : 0≤p) (hp' : p≤burden b q j) :
    4*basicTest b q x j p+(b-q)*y≤0 := by
  have hq := h.large
  have hb := h.order
  have h₁ := h.reach
  have h₂ := h.lower
  have h₃ := h.room
  have h₄ := ho.big h
  have h₅ := ho.high
  have h₆ := hc.cap
  have h₇ := hc.bound
  have h₈ := hc.large
  have h₉ := hc.reserve h
  have hr := ho.raw
  have h₀ := Int.mul_nonneg (show 0≤m-j+1 by omega) (show 0≤burden b q j-p by omega)
  have hd := Int.mul_nonneg (show 0≤m-(b+3*q-3-x) by have := hc.m0;omega) hp
  have hm := Int.mul_nonneg (show 0≤q-1-t by omega)
    (show 0≤8*(j+2)-(4*x+y) by omega)
  have hn := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤j+2 by omega)
  unfold basicTest
  grind only

theorem Trim.strongPart (hc : Trim b q m x y j) (h : HallBook b q t r m L β ψ E D C)
    (ho : Obstacle b q t r m L β ψ j) (hp : 2*q-2≤p) (hp' : p≤burden b q j) :
    4*((t-r)*(2*m+5-(t-r))-(j+2-(t-r))*(t-2*r)-burden b q j*(m-j+1))+
      (q-1-t)*(4*x+y) ≤
    4*((q-2)*(2*(b+3*q-3-x)-j+3)+(j+2-(q-2))-p*(b+3*q-2-x-j)) := by
  have hq := h.large
  have hb := h.order
  have h₁ := h.reach
  have h₂ := h.lower
  have h₃ := h.room
  have h₄ := h.upper
  have h₅ := ho.high
  have h₆ := hc.cap
  have h₇ := hc.bound
  have h₈ := hc.m0
  have h₀ := Int.mul_nonneg (show 0≤m-j+1 by omega) (show 0≤burden b q j-p by omega)
  have hm := Int.mul_nonneg (show 0≤q-1-t by omega)
    (show 0≤4*(2*m-j+2)-(4*x+y) by omega)
  have hn := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤2*m-2*j+t-r by omega)
  have he := Int.mul_nonneg (show 0≤m-(b+3*q-3-x) by omega) (show 0≤p-2*(q-2) by omega)
  grind only

theorem Trim.strong (hc : Trim b q m x y j) (h : HallBook b q t r m L β ψ E D C)
    (ho : Obstacle b q t r m L β ψ j) (hp : 2*q-2≤p) (hp' : p≤burden b q j) :
    4*outerTest b q x j p+(b-q)*y≤0 := by
  have hq := h.large
  have hb := h.order
  have ht := h.reach
  have hr := h.lower
  have hj := ho.big h
  have h₁ := ho.strong (by omega)
  have h₂ := hc.strongPart h ho hp hp'
  have h₃ := hc.reserve h
  unfold outerTest
  grind only

theorem Trim.extra (hc : Trim b q m x y j) (h : HallBook b q t r m L β ψ E D C)
    (ho : Obstacle b q t r m L β ψ j) (hp : 2*q≤p) (hp' : p≤burden b q j)
    (hu : p≤2*q+2*b) :
    extraTest b q x j p≤0 := by
  have hq := h.large
  have hb := h.order
  have ht := h.reach
  have hr := h.lower
  have hj := ho.big h
  have h₁ := ho.extra (by omega)
  have h₂ := hc.strongPart h ho (by omega : 2*q-2≤p) hp'
  have h₃ := hc.trade h (a:=p-2*q) (by omega) (by omega)
  have h₄ := Int.mul_nonneg (show 0≤burden b q j+2*r-p by omega) h.rows
  have h₅ := Int.mul_nonneg (show 0≤q-1-t by omega)
    (show 0≤4*x+y by have := hc.bonus;have := hc.pos;omega)
  have h₆ := Int.mul_nonneg (show 0≤p-2*q by omega) hc.bonus
  unfold extraTest outerTest
  grind only

end
end OddForest
