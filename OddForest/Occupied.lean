import OddForest.Accounts

/-! Retained-order inequalities for an exterior in which every vertex sees the cycle. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q t r w L u e y d a z : Int}

set_option maxHeartbeats 2500000

theorem quad_bern {a b d x u v : Int} (hl : u≤x) (hu : x≤v)
    (h₁ : 0<quad a b d u 1) (h₂ : 0< -2*a*u*v+b*(u+v)+2*d)
    (h₃ : 0<quad a b d v 1) : 0<quad a b d x 1 := by
  by_cases h : u=v
  · rw [show x=u by omega]
    exact h₁
  have hp : 0<v-u := by omega
  have h₀ : (v-u)*(v-u)*quad a b d x 1 =
      (v-x)*(v-x)*quad a b d u 1+
        (v-x)*(x-u)*(-2*a*u*v+b*(u+v)+2*d)+(x-u)*(x-u)*quad a b d v 1 := by
    unfold quad;grind only
  have hm := Int.mul_nonneg
    (Int.mul_nonneg (show 0≤v-x by omega) (show 0≤x-u by omega))
    (show 0≤ -2*a*u*v+b*(u+v)+2*d by omega)
  have h₄ : 0<(v-u)*(v-u)*quad a b d x 1 := by
    by_cases h' : x=u
    · have := Int.mul_pos (Int.mul_pos (show 0<v-x by omega) (show 0<v-x by omega)) h₁
      have := Int.mul_nonneg (sq_pos (x-u)) (show 0≤quad a b d v 1 by omega)
      omega
    have := Int.mul_pos (Int.mul_pos (show 0<x-u by omega) (show 0<x-u by omega)) h₃
    have := Int.mul_nonneg (sq_pos (v-x)) (show 0≤quad a b d u 1 by omega)
    omega
  exact Int.pos_of_mul_pos_right h₄ (Int.mul_pos hp hp)

private theorem occupiedStart (hq : 5≤q) (hb : 2*q≤b+1) (ht : 3≤t) (hu : t+1≤q) :
    0 < 2*b*b*b+2*b*b*q-16*b*b-6*b*q*q+8*b*q*t-4*b*q-9*b*t*t+24*b*t-14*b-2*q*q*q+4*q*q-2*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let m : Int := 9*b
  let u := 8*b*q+24*b
  let v := 2*b*b*b+2*b*b*q-16*b*b-6*b*q*q-4*b*q-14*b-2*q*q*q+4*q*q-2*q
  have h0 : 0 < quad m u v 3 1 := by
    rw [show quad m u v 3 1 =
        x*(x*(x*(10)+y*(26)+104)+y*(y*(14)+188)+300)+y*(y*(y*(2)+48)+305)+155 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-1) 1 := by
    rw [show quad m u v (q-1) 1 =
        x*(x*(x*(8)+y*(25)+95)+y*(y*(14)+188)+302)+y*(y*(y*(2)+48)+306)+164 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hm : 0≤m := by unfold m;omega
  have hf := quad_between (x:=t) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem occupiedEnd (hq : 6≤q) (hb : 2*q≤b+1) (ht : 3≤t) (hu : t+1≤q) :
    0 < 8*b*b*b+8*b*b*q-12*b*b*t-28*b*b-24*b*q*q+24*b*q*t+8*b*q-12*b*t*t-20*b*t+76*b-8*q*q*q+4*q*q*t+4*q*q-4*q*t+4*q := by
  let x := q-6
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let m : Int := 12*b
  let u := -12*b*b+24*b*q-20*b+4*q*q-4*q
  let v := 8*b*b*b+8*b*b*q-28*b*b-24*b*q*q+8*b*q+76*b-8*q*q*q+4*q*q+4*q
  have h0 : 0 < quad m u v 3 1 := by
    rw [show quad m u v 3 1 =
        x*(x*(x*(40)+y*(104)+536)+y*(y*(56)+960)+2152)+y*(y*(y*(8)+248)+2076)+2276 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-1) 1 := by
    rw [show quad m u v (q-1) 1 =
        x*(x*(x*(20)+y*(68)+200)+y*(y*(44)+652)+536)+y*(y*(y*(8)+224)+1604)+228 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hm : 0≤m := by unfold m;omega
  have hf := quad_between (x:=t) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

theorem occupiedInner (hq : 5≤q) (hb : 2*q≤b+1) (hr : 1≤r) (hr₁ : 2*r<t) (hu : t+1≤q) :
    0 < orderMargin b q t r (q-t) 0 := by
  unfold orderMargin orderCost offset rate twiceSpare needed twinNear loss
  have h0 := occupiedStart hq hb (show 3≤t by omega) hu
  by_cases hh : r=1
  · subst r;grind only
  have h1 := occupiedEnd (by omega) hb (show 3≤t by omega) hu
  let m : Int := 16*b
  let u := -6*b*b-4*b*q+20*b*t-14*b+2*q*q-2*q
  let v := 2*b*b*b+2*b*b*q-10*b*b-6*b*q*q+8*b*q*t-9*b*t*t+4*b*t+16*b-2*q*q*q+2*q*q
  have hm : 0≤m := by unfold m;omega
  have h2 : 0<quad m u v 1 1 := by unfold quad m u v;grind only
  have h3 : 0<quad m u v (t-1) 2 := by unfold quad m u v;grind only
  have ht := quad_between (x:=r) hm (by decide) (by decide) (by omega) (by omega) h2 h3
  unfold quad m u v at ht
  grind only

private theorem occupiedLargeCost (hq : 5≤q) (hb : 2*q≤b) (ht : 2≤t) (hu : t+2≤q) :
    0 < 8*b*b*b+8*b*b*q-12*b*b*t-40*b*b-24*b*q*q+24*b*q*t-12*b*t*t-12*b*t+64*b-8*q*q*q+4*q*q*t+8*q*q-4*q*t := by
  let x := q-5
  let y := b-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let m : Int := 12*b
  let u := -12*b*b+24*b*q-12*b+4*q*q-4*q
  let v := 8*b*b*b+8*b*b*q-40*b*b-24*b*q*q+64*b-8*q*q*q+8*q*q
  have h0 : 0 < quad m u v 2 1 := by
    rw [show quad m u v 2 1 =
        x*(x*(x*(40)+y*(104)+456)+y*(y*(56)+832)+1536)+y*(y*(y*(8)+216)+1552)+1280 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(20)+y*(68)+208)+y*(y*(44)+604)+668)+y*(y*(y*(8)+204)+1360)+640 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hm : 0≤m := by unfold m;omega
  have hf := quad_between (x:=t) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

theorem occupiedLarge (hq : 5≤q) (hb : 2*q≤b) (ht : 2≤t) (hu : t+2≤q) (hr : t=2*r) :
    0 < orderMargin b q t r (q-t) 0 := by
  unfold orderMargin orderCost offset rate twiceSpare needed twinNear loss
  have := occupiedLargeCost hq hb ht hu
  subst t;grind only

private theorem occupiedDeepCost (hq : 7≤q) (hb : 2*q≤b+1) (ht : 4≤t) (hu : t+2≤q) :
    0 < 8*b*b*b+8*b*b*q-12*b*b*t-40*b*b-24*b*q*q+24*b*q*t-12*b*t*t-12*b*t+64*b-8*q*q*q+4*q*q*t+8*q*q-4*q*t := by
  let x := q-7
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let m : Int := 12*b
  let u := -12*b*b+24*b*q-12*b+4*q*q-4*q
  let v := 8*b*b*b+8*b*b*q-40*b*b-24*b*q*q+64*b-8*q*q*q+8*q*q
  have h0 : 0 < quad m u v 4 1 := by
    rw [show quad m u v 4 1 =
        x*(x*(x*(40)+y*(104)+600)+y*(y*(56)+1088)+2464)+y*(y*(y*(8)+280)+2544)+1648 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(20)+y*(68)+260)+y*(y*(44)+788)+908)+y*(y*(y*(8)+268)+2280)+412 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hm : 0≤m := by unfold m;omega
  have hf := quad_between (x:=t) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

theorem occupiedDeep (hq : 7≤q) (hb : 2*q≤b+1) (ht : 4≤t) (hu : t+2≤q) (hr : t=2*r) :
    0 < orderMargin b q t r (q-t) 0 := by
  unfold orderMargin orderCost offset rate twiceSpare needed twinNear loss
  have := occupiedDeepCost hq hb ht hu
  subst t;grind only

theorem occupiedSmall (hq : 6≤q) (hb : 2*q≤b+1) (ht : t=2) (hr : r=1) :
    0 < orderMargin b q t r (q-t) 0 := by
  unfold orderMargin orderCost offset rate twiceSpare needed twinNear loss
  subst t;subst r
  let x := q-6
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₁ : 0 < 2*b*b*b+2*b*b*q-16*b*b-6*b*q*q+12*b*q-2*b-2*q*q*q+4*q*q-2*q := by
    rw [show 2*b*b*b+2*b*b*q-16*b*b-6*b*q*q+12*b*q-2*b-2*q*q*q+4*q*q-2*q =
        x*(x*(x*(10)+y*(26)+118)+y*(y*(14)+232)+396)+y*(y*(y*(2)+62)+492)+272 by
      unfold x y
      grind only]
    ipositivity
  grind only

theorem occupiedClique (hq : 5≤q) (hb : 2*q≤b+1) (hl : q=t+1) (hr : t=2*r) :
    0 < orderCost b q t r (q-t) 0-8*rate b q t r (q-t)*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₁ : 0 < 16*b*b-16*b*q-16*b-12*q*q-24*q+68 := by
    rw [show 16*b*b-16*b*q-16*b-12*q*q-24*q+68 =
        x*(x*(20)+y*(48)+96)+y*(y*(16)+192)+80 by
      unfold x y
      grind only]
    ipositivity
  unfold orderCost offset rate needed twinNear loss
  subst q;subst t;grind only

theorem occupiedLong (hq : 5≤q) (hb : 2*q+1≤b) (hl : q=t+1) (hr : t=2*r) :
    0 < orderMargin b q t r (q-t) 0 := by
  let x := q-5
  let y := b-2*q-1
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₁ : 0 < 8*b*b*b-4*b*b*q-28*b*b-12*b*q*q-12*b*q+64*b-4*q*q*q+4*q := by
    rw [show 8*b*b*b-4*b*b*q-28*b*b-12*b*q*q-12*b*q+64*b-4*q*q*q+4*q =
        x*(x*(x*(20)+y*(68)+232)+y*(y*(44)+644)+872)+y*(y*(y*(8)+216)+1552)+1104 by
      unfold x y
      grind only]
    ipositivity
  unfold orderMargin twiceSpare orderCost offset rate needed twinNear loss
  subst q;subst t;grind only

theorem occupiedShort (hq : 5≤q) (hb : 2*q≤b+1) (hl : q=t+1) (hr : t=2*r) :
    0 < orderMargin b q t r (q-t) 9 := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₁ : 0 < 8*b*b*b-4*b*b*q-28*b*b-12*b*q*q-12*b*q+208*b-4*q*q*q+4*q := by
    rw [show 8*b*b*b-4*b*b*q-28*b*b-12*b*q*q-12*b*q+208*b-4*q*q*q+4*q =
        x*(x*(x*(20)+y*(68)+96)+y*(y*(44)+468)+48)+y*(y*(y*(8)+168)+928)+96 by
      unfold x y
      grind only]
    ipositivity
  unfold orderMargin twiceSpare orderCost offset rate needed twinNear loss
  subst q;subst t;grind only


end
end OddForest
