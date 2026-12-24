import OddForest.Occupied

/-! Retained-order inequalities when at least one exterior vertex has no contacts. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q t r w L u e y d a z : Int}

set_option maxHeartbeats 2500000

private theorem silentStart (hq : 5≤q) (hb : 2*q≤b+1) (ht : 3≤t) (hu : t+1≤q) :
    0 < 2*b*b*b+2*b*b*t-12*b*b-6*b*q*q+4*b*q*t+14*b*q-5*b*t*t+10*b*t-18*b-4*q*q*q+2*q*q*t+6*q*q-2*q*t-2*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let m : Int := 5*b
  let u := 2*b*b+4*b*q+10*b+2*q*q-2*q
  let v := 2*b*b*b-12*b*b-6*b*q*q+14*b*q-18*b-4*q*q*q+6*q*q-2*q
  have h0 : 0 < quad m u v 3 1 := by
    rw [show quad m u v 3 1 =
        x*(x*(y*(18)+22)+y*(y*(12)+158)+156)+y*(y*(y*(2)+48)+325)+255 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-1) 1 := by
    rw [show quad m u v (q-1) 1 =
        x*(x*(x*(8)+y*(25)+101)+y*(y*(14)+196)+384)+y*(y*(y*(2)+50)+356)+412 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hm : 0≤m := by unfold m;omega
  have hf := quad_between (x:=t) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem silentEnd (hq : 6≤q) (hb : 2*q≤b+1) (ht : 3≤t) (hu : t+1≤q) :
    0 < 8*b*b*b-4*b*b*t-12*b*b-24*b*q*q+8*b*q*t+80*b*q+4*b*t*t-84*b*t+84*b-16*q*q*q+12*q*q*t+12*q*q-12*q*t+4*q := by
  let x := q-6
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let m : Int := -4*b
  let u := -4*b*b+8*b*q-84*b+12*q*q-12*q
  let v := 8*b*b*b-12*b*b-24*b*q*q+80*b*q+84*b-16*q*q*q+12*q*q+4*q
  have h0 : 0 < quad m u v 3 1 := by
    rw [show quad m u v 3 1 =
        x*(x*(y*(72)+88)+y*(y*(48)+776)+800)+y*(y*(y*(8)+240)+2004)+1732 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-1) 1 := by
    rw [show quad m u v (q-1) 1 =
        x*(x*(x*(20)+y*(68)+208)+y*(y*(44)+676)+792)+y*(y*(y*(8)+232)+1820)+1396 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h2 : 0 < -2*m*3*(q-1)+u*(3+(q-1))+2*v := by
    rw [show -2*m*3*(q-1)+u*(3+(q-1))+2*v =
        x*(x*(x*(12)+y*(136)+220)+y*(y*(92)+1436)+1384)+y*(y*(y*(16)+472)+3808)+2952 by
      unfold m u v x y
      grind only]
    ipositivity
  have hf := quad_bern (x:=t) ht (by omega) h0 h2 h1
  unfold quad m u v at hf
  grind only

theorem silentInner (hq : 5≤q) (hb : 2*q≤b+1) (hr : 1≤r) (hr₁ : 2*r<t) (hu : t+1≤q) :
    0 < orderMargin b q t r 0 (b+t-r) := by
  unfold orderMargin orderCost offset rate twiceSpare needed twinNear loss
  have h0 := silentStart hq hb (show 3≤t by omega) hu
  by_cases hh : r=1
  · subst r;grind only
  have h1 := silentEnd (by omega) hb (show 3≤t by omega) hu
  let m : Int := 16*b
  let u := -6*b*b-4*b*q+20*b*t-18*b+2*q*q-2*q
  let v := 2*b*b*b+2*b*b*t-6*b*b-6*b*q*q+4*b*q*t+18*b*q-5*b*t*t-10*b*t+16*b-4*q*q*q+2*q*q*t+4*q*q-2*q*t
  have hm : 0≤m := by unfold m;omega
  have h2 : 0<quad m u v 1 1 := by unfold quad m u v;grind only
  have h3 : 0<quad m u v (t-1) 2 := by unfold quad m u v;grind only
  have ht := quad_between (x:=r) hm (by decide) (by decide) (by omega) (by omega) h2 h3
  unfold quad m u v at ht
  grind only

private theorem silentLargeCost (hq : 5≤q) (hb : 2*q≤b) (ht : 2≤t) (hu : t+2≤q) :
    0 < 8*b*b*b-4*b*b*t-24*b*b-24*b*q*q+8*b*q*t+72*b*q+4*b*t*t-76*b*t+64*b-16*q*q*q+12*q*q*t+16*q*q-12*q*t := by
  let x := q-5
  let y := b-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let m : Int := -4*b
  let u := -4*b*b+8*b*q-76*b+12*q*q-12*q
  let v := 8*b*b*b-24*b*b-24*b*q*q+72*b*q+64*b-16*q*q*q+16*q*q
  have h0 : 0 < quad m u v 2 1 := by
    rw [show quad m u v 2 1 =
        x*(x*(y*(72)+88)+y*(y*(48)+680)+712)+y*(y*(y*(8)+208)+1528)+1360 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(20)+y*(68)+144)+y*(y*(44)+580)+428)+y*(y*(y*(8)+204)+1432)+1040 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h2 : 0 < -2*m*2*(q-2)+u*(2+(q-2))+2*v := by
    rw [show -2*m*2*(q-2)+u*(2+(q-2))+2*v =
        x*(x*(x*(12)+y*(136)+176)+y*(y*(92)+1252)+1052)+y*(y*(y*(16)+412)+2956)+2360 by
      unfold m u v x y
      grind only]
    ipositivity
  have hf := quad_bern (x:=t) ht (by omega) h0 h2 h1
  unfold quad m u v at hf
  grind only

theorem silentLarge (hq : 5≤q) (hb : 2*q≤b) (ht : 2≤t) (hu : t+2≤q) (hr : t=2*r) :
    0 < orderMargin b q t r 0 (b+t-r) := by
  unfold orderMargin orderCost offset rate twiceSpare needed twinNear loss
  have := silentLargeCost hq hb ht hu
  subst t;grind only

private theorem silentDeepCost (hq : 7≤q) (hb : 2*q≤b+1) (ht : 4≤t) (hu : t+2≤q) :
    0 < 8*b*b*b-4*b*b*t-24*b*b-24*b*q*q+8*b*q*t+72*b*q+4*b*t*t-76*b*t+64*b-16*q*q*q+12*q*q*t+16*q*q-12*q*t := by
  let x := q-7
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let m : Int := -4*b
  let u := -4*b*b+8*b*q-76*b+12*q*q-12*q
  let v := 8*b*b*b-24*b*b-24*b*q*q+72*b*q+64*b-16*q*q*q+16*q*q
  have h0 : 0 < quad m u v 4 1 := by
    rw [show quad m u v 4 1 =
        x*(x*(y*(72)+40)+y*(y*(48)+856)+264)+y*(y*(y*(8)+272)+2392)+16 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(20)+y*(68)+196)+y*(y*(44)+764)+436)+y*(y*(y*(8)+268)+2304)+52 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h2 : 0 < -2*m*4*(q-2)+u*(4+(q-2))+2*v := by
    rw [show -2*m*4*(q-2)+u*(4+(q-2))+2*v =
        x*(x*(x*(12)+y*(136)+168)+y*(y*(92)+1612)+588)+y*(y*(y*(16)+540)+4692)+16 by
      unfold m u v x y
      grind only]
    ipositivity
  have hf := quad_bern (x:=t) ht (by omega) h0 h2 h1
  unfold quad m u v at hf
  grind only

theorem silentDeep (hq : 7≤q) (hb : 2*q≤b+1) (ht : 4≤t) (hu : t+2≤q) (hr : t=2*r) :
    0 < orderMargin b q t r 0 (b+t-r) := by
  unfold orderMargin orderCost offset rate twiceSpare needed twinNear loss
  have := silentDeepCost hq hb ht hu
  subst t;grind only

theorem silentSmall (hq : 6≤q) (hb : 2*q≤b+1) (ht : t=2) (hr : r=1) :
    0 < orderMargin b q t r 0 (b+t-r) := by
  unfold orderMargin orderCost offset rate twiceSpare needed twinNear loss
  subst t;subst r
  let x := q-6
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₁ : 0 < 2*b*b*b-8*b*b-6*b*q*q+22*b*q-18*b-4*q*q*q+10*q*q-6*q := by
    rw [show 2*b*b*b-8*b*b-6*b*q*q+22*b*q-18*b-4*q*q*q+10*q*q-6*q =
        x*(x*(y*(18)+4)+y*(y*(12)+182)+28)+y*(y*(y*(2)+58)+448)+32 by
      unfold x y
      grind only]
    ipositivity
  grind only

theorem silentClique (hq : 5≤q) (hb : 2*q≤b+1) (hl : q=t+1) (hr : t=2*r) :
    0 < orderCost b q t r 0 (b+t-r)-8*rate b q t r 0*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₁ : 0 < 16*b*b-16*b*q-12*q*q-48*q+156 := by
    rw [show 16*b*b-16*b*q-12*q*q-48*q+156 =
        x*(x*(20)+y*(48)+104)+y*(y*(16)+208)+192 by
      unfold x y
      grind only]
    ipositivity
  unfold orderCost offset rate needed twinNear loss
  subst q;subst t;grind only

theorem silentLong (hq : 5≤q) (hb : 2*q≤b) (hl : q=t+1) (hr : t=2*r) :
    0 < orderMargin b q t r 0 (b+t-r) := by
  let x := q-5
  let y := b-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₁ : 0 < 8*b*b*b-4*b*b*q-20*b*b-12*b*q*q-20*b*q+144*b-4*q*q*q-8*q*q+12*q := by
    rw [show 8*b*b*b-4*b*b*q-20*b*b-12*b*q*q-20*b*q+144*b-4*q*q*q-8*q*q+12*q =
        x*(x*(x*(20)+y*(68)+172)+y*(y*(44)+580)+520)+y*(y*(y*(8)+200)+1344)+800 by
      unfold x y
      grind only]
    ipositivity
  unfold orderMargin twiceSpare orderCost offset rate needed twinNear loss
  subst q;subst t;grind only

theorem silentShort (hq : 7≤q) (hb : 2*q≤b+1) (hl : q=t+1) (hr : t=2*r) :
    0 < orderMargin b q t r 0 (b+t-r) := by
  let x := q-7
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₁ : 0 < 8*b*b*b-4*b*b*q-20*b*b-12*b*q*q-20*b*q+144*b-4*q*q*q-8*q*q+12*q := by
    rw [show 8*b*b*b-4*b*b*q-20*b*b-12*b*q*q-20*b*q+144*b-4*q*q*q-8*q*q+12*q =
        x*(x*(x*(20)+y*(68)+224)+y*(y*(44)+764)+640)+y*(y*(y*(8)+264)+2224)+192 by
      unfold x y
      grind only]
    ipositivity
  unfold orderMargin twiceSpare orderCost offset rate needed twinNear loss
  subst q;subst t;grind only


end
end OddForest
