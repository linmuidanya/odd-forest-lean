import OddForest.Normalize

/-! Polynomial comparisons for the two cut tests before the end positions dominate. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q t r m L β ψ E D C j a u v R ρ : Int} {x y p d k : Int}


structure Alarm (b q x y j : Int) : Prop where
  large : 5≤q
  order : 2*q≤b+1
  cap : x≤2*q-3
  pos : 0≤x
  bonus : 0≤y
  full : 2*q-2≤j → 0<x → y=q-5
  lo : b-q<j
  hi : j+1≤b+q
  raw : ∀ p,0≤p → p≤burden b q j → 4*basicTest b q x j p+(b-q)*y≤0
  strong : ∀ p,2*q-2≤p → p≤burden b q j → 4*outerTest b q x j p+(b-q)*y≤0
  extra : ∀ p,2*q≤p → p≤burden b q j → p≤2*q+2*b → extraTest b q x j p≤0

theorem HallBook.alarm (h : HallBook b q t r m L β ψ E D C)
    (ho : Obstacle b q t r m L β ψ j) :
    Alarm b q (updatedRows b q m) (slotBonus q (updatedRows b q m) j) j := by
  have hc := h.trim j
  exact ⟨h.large,h.order,hc.cap,hc.pos,hc.bonus,hc.full,ho.big h,ho.high,
    fun _ hp hp' => hc.raw h ho hp hp',fun _ hp hp' => hc.strong h ho hp hp',
    fun _ hp hp' => hc.extra h ho hp hp'⟩

theorem Alarm.first (h : Alarm b q x y j) : b<j := by
  have hb := h.order
  have hq := h.large
  have hj := h.lo
  have hx := h.cap
  have h₀ := h.bonus
  have he := h.raw j (by omega) (by unfold burden;omega)
  apply Int.lt_of_not_ge
  intro hh
  have h₁ := Int.mul_nonneg (show 0≤j-(b-q) by omega) (show 0≤2*q-3-x by omega)
  have h₂ := Int.mul_nonneg (show 0≤b-j by omega) (show 0≤j+q-5 by omega)
  have h₃ := Int.mul_nonneg (show 0≤b-2*q+1 by omega) (show 0≤q+2 by omega)
  have h₄ := Int.mul_nonneg (show 0≤b-q by omega) h₀
  unfold basicTest at he
  grind only

theorem Alarm.bound (h : Alarm b q x y j) : b≤3*q-2 := by
  have hb := h.order
  have hq := h.large
  have hj := h.first
  have hu := h.hi
  have hx := h.cap
  have ht := h.pos
  have h₀ := h.bonus
  have he := h.strong j (by omega) (by unfold burden;omega)
  apply Int.le_of_not_gt
  intro hh
  have h₁ := Int.mul_nonneg (show 0≤b+q-1-j by omega) (show 0≤j-3*q+x+4 by omega)
  have h₂ := Int.mul_nonneg (show 0≤b-3*q+1 by omega) (show 0≤q by omega)
  have h₃ := Int.mul_nonneg (show 0≤b-q by omega) h₀
  unfold outerTest at he
  grind only

theorem Alarm.central (h : Alarm b q x y j) : 2*(b-q)<j := by
  have hb := h.order
  have hq := h.large
  have hj := h.first
  have hu := h.hi
  have hw := h.bound
  have hx := h.cap
  have ht := h.pos
  have h₀ := Int.mul_nonneg (show 0≤b-q by omega) h.bonus
  apply Int.lt_of_not_ge
  intro hh
  by_cases hl : x≤2*(3*q-b)
  · have he := h.raw j (by omega) (by unfold burden;omega)
    have h₁ := Int.mul_nonneg (show 0≤j-(b-q) by omega)
      (show 0≤2*(3*q-b)-x by omega)
    have h₂ := Int.mul_nonneg (show 0≤2*(b-q)-j by omega)
      (show 0≤j+(3*q-b)-2 by omega)
    unfold basicTest at he
    grind only
  have he := h.strong j (by omega) (by unfold burden;omega)
  have h₁ := Int.mul_nonneg (show 0≤2*(b-q)-j by omega)
    (show 0≤j-b+x-2*(3*q-b)+5 by omega)
  have h₂ := Int.mul_nonneg (show 0≤3*q-b by omega) (show 0≤x-2*(3*q-b) by omega)
  unfold outerTest at he
  grind only


theorem Alarm.terminal (h : Alarm b q x y j) (hd : d=3*q-b)
    (hk : k=j-2*(b-q)) : 2*k<d := by
  have hb := h.order
  have hq := h.large
  have hj := h.central
  have hu := h.hi
  have hw := h.bound
  have hx := h.cap
  have hi := h.first
  have he := h.extra (2*(j+q-b)) (by omega) (by unfold burden;omega) (by omega)
  apply Int.lt_of_not_ge
  intro hh
  have h₁ := Int.mul_nonneg (show 0≤k by omega) (show 0≤q-d+1 by omega)
  have h₂ := Int.mul_nonneg (show 0≤2*k-d by omega) (show 0≤2*d-k-3 by omega)
  unfold extraTest outerTest at he
  have hd' : b=3*q-d := by omega
  have hk' : j=2*(b-q)+k := by omega
  rw [hk',hd'] at he
  grind only

theorem Alarm.narrow (h : Alarm b q x y j) (hd : d=3*q-b)
    (hk : k=j-2*(b-q)) : 0<x := by
  have hb := h.order
  have hq := h.large
  have hj := h.central
  have hw := h.bound
  have hi := h.first
  have hr := h.terminal hd hk
  have he := h.raw (2*(j+q-b)) (by omega) (by unfold burden;omega)
  have h₀ := Int.mul_nonneg (show 0≤b-q by omega) h.bonus
  apply Int.lt_of_not_ge
  intro hh
  have h₁ := Int.mul_nonneg (show 0≤d-k by omega) (show 0≤2*q-(d-k) by omega)
  have h₂ := Int.mul_nonneg (show 0≤k by omega) (show 0≤q by omega)
  have hx : x=0 := by have := h.pos;omega
  have hd' : b=3*q-d := by omega
  have hk' : j=2*(b-q)+k := by omega
  unfold basicTest at he
  rw [hk',hd',hx] at he
  rw [hd'] at h₀
  grind only

def bridge (d q k : Int) :=
  4*k*k+4*k*q-6*d*k-16*d+16*q+48+(2*q-d)*(q-5)

theorem bridge_pos (hq : 5≤q) (hd : d≤q+1) (hk : 0≤k) : 0<bridge d q k := by
  have h₁ := sq_pos (4*k-q-3)
  have h₂ := sq_pos (q-5)
  have h₃ := Int.mul_nonneg (show 0≤q+1-d by omega) (show 0≤6*k+q+11 by omega)
  unfold bridge
  grind only

theorem Alarm.impossible (h : Alarm b q x y j) : False := by
  let d := 3*q-b
  let k := j-2*(b-q)
  have hb := h.order
  have hq := h.large
  have hj := h.central
  have hw := h.bound
  have hi := h.first
  have ht := h.cap
  have hr : 2*k<d := h.terminal rfl rfl
  have hd' : b=3*q-d := by unfold d;omega
  have hk' : j=2*(b-q)+k := by unfold k;omega
  have hk : 0≤k := by omega
  have hd : d≤q+1 := by omega
  have hy := h.full (by omega) (h.narrow rfl rfl)
  have hh := bridge_pos hq hd hk
  unfold bridge at hh
  by_cases hs : 2*x≤4*d-3*k
  · have he := h.raw (2*(j+q-b)) (by omega) (by unfold burden;omega)
    have h₁ := Int.mul_nonneg (show 0≤4*d-3*k-2*x by omega) (show 0≤2*q+2*k-d by omega)
    unfold basicTest at he
    rw [hy,hk',hd'] at he
    grind only
  have he := h.strong (2*(j+q-b)) (by omega) (by unfold burden;omega)
  unfold outerTest at he
  rw [hy,hk',hd'] at he
  by_cases hz : 4≤d-2*k
  · have h₁ := Int.mul_nonneg (show 0≤2*x-4*d+3*k by omega) (show 0≤d-2*k-4 by omega)
    grind only
  have h₁ := Int.mul_nonneg (show 0≤2*q-3-x by omega) (show 0≤4-d+2*k by omega)
  have h₂ := Int.mul_nonneg (show 0≤2*d-3*k by omega) (show 0≤q-d+1 by omega)
  have h₃ := Int.mul_nonneg hk (show 0≤d-2*k by omega)
  have h₄ := Int.mul_nonneg (show 0≤2*q-d by omega) (show 0≤q-5 by omega)
  grind only


section
variable {H X U : VSet n} {D : WalkList n} {slots : List (WalkList n)} {q Z : Nat}

theorem Recruits.assign (h : Recruits G H X S q Z t r β ψ C)
    (hp : Positions H D q slots) (hk : Ranked G H X D)
    (hu : inside U X) (hc : card U+3=card X) :
    Assignable G (unionV U S) slots := by
  apply assignment
  intro I V hb
  exact (h.book.alarm (h.block hp hk hu hc hb)).impossible

end

end
end OddForest
