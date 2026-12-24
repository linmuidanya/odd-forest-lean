import OddForest.Twin

/-! Transition certificates for the two-sided missing-edge bound. The two interval variables are the exterior shortfall and the spoke count. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q k p l t w d : Int}

set_option maxHeartbeats 1400000

theorem costSingle (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 12*b*b*l-4*b*b-12*b*l*l-8*b*l-8*b*q+20*b-4*l*q*q+4*l*q-4*q*q+4*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 12*b
  let u := 12*b*b-8*b-4*q*q+4*q
  let v := -4*b*b-8*b*q+20*b-4*q*q+4*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(8)+y*(24)+64)+y*(y*(8)+104)+128 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(20)+y*(36)+224)+y*(y*(12)+256)+804)+y*(y*(32)+424)+904 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem narrowTwo (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 12*b*b*l+8*b*b-12*b*l*l-24*b*l-8*b*q-4*l*q*q+4*l*q-8*q*q+8*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 12*b
  let u := 12*b*b-24*b-4*q*q+4*q
  let v := 8*b*b-8*b*q-8*q*q+8*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(52)+y*(72)+388)+y*(y*(20)+284)+696 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(20)+y*(36)+236)+y*(y*(12)+288)+920)+y*(y*(44)+572)+1184 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem narrowQuarter (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 32*b*b*b+80*b*b*l-16*b*b*q-32*b*b-144*b*l*l-32*b*l*q+16*b*l-48*b*q*q+16*b*q+128*b-48*l*q*q+48*l*q-16*q*q*q+16*q*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 144*b
  let u := 80*b*b-32*b*q+16*b-48*q*q+48*q
  let v := 32*b*b*b-16*b*b*q-32*b*b-48*b*q*q+16*b*q+128*b-16*q*q*q+16*q*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(80)+y*(272)+1056)+y*(y*(176)+2544)+4608)+y*(y*(y*(32)+832)+5920)+6656 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(y*(416)+320)+y*(y*(256)+3552)+2496)+y*(y*(y*(32)+992)+7360)+4736 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

theorem narrow1 (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) (hk : k=2*b+q-l)
    (hp : 2≤p) (hp₁ : 4*p≤k) :
    0 < 4*b*(needed k l+p*(k-2)-2)-4*(p+l)*twiceSpare b q l := by
  have hb₀ : 0≤b := by omega
  let m : Int := 0
  let u := 4*b*b-12*b*l-4*b*q-4*b-4*q*q+4*q
  let v := 12*b*b*l-12*b*l*l+8*b-4*l*q*q+4*l*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (2) (1) := by
    have := narrowTwo hq hb hl hu
    unfold quad m u v
    grind only
  have h1 : 0 < quad m u v (2*b-l+q) (4) := by
    have := narrowQuarter hq hb hl hu
    unfold quad m u v
    grind only
  have hf := quad_between (x:=p) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  unfold needed twiceSpare
  rw [hk]
  grind only

private theorem wideAQuarter (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 32*b*b*b+80*b*b*l-16*b*b*q-32*b*b-144*b*l*l-32*b*l*q+16*b*l-48*b*q*q+16*b*q+112*b-48*l*q*q+48*l*q-16*q*q*q+16*q*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 144*b
  let u := 80*b*b-32*b*q+16*b-48*q*q+48*q
  let v := 32*b*b*b-16*b*b*q-32*b*b-48*b*q*q+16*b*q+112*b-16*q*q*q+16*q*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(80)+y*(272)+1056)+y*(y*(176)+2544)+4576)+y*(y*(y*(32)+832)+5904)+6512 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(y*(416)+320)+y*(y*(256)+3552)+2464)+y*(y*(y*(32)+992)+7344)+4592 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem wideAThird (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 26*b*b*b+37*b*b*l-b*b*q-18*b*b-79*b*l*l-22*b*l*q+9*b*l-25*b*q*q+9*b*q+63*b-27*l*q*q+27*l*q-9*q*q*q+9*q*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 79*b
  let u := 37*b*b-22*b*q+9*b-27*q*q+27*q
  let v := 26*b*b*b-b*b*q-18*b*b-25*b*q*q+9*b*q+63*b-9*q*q*q+9*q*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(145)+y*(283)+1924)+y*(y*(155)+2583)+8470)+y*(y*(y*(26)+716)+5873)+12375 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(64)+y*(330)+1108)+y*(y*(192)+2926)+5866)+y*(y*(y*(26)+790)+6371)+9783 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem wideAOffset (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 32*b*b*b+208*b*b*l-16*b*b*q-32*b*b-464*b*l*l+32*b*l*q+16*b*l-48*b*q*q+16*b*q+112*b-48*l*q*q+48*l*q-16*q*q*q+16*q*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 464*b
  let u := 208*b*b+32*b*q+16*b-48*q*q+48*q
  let v := 32*b*b*b-16*b*b*q-32*b*b-48*b*q*q+16*b*q+112*b-16*q*q*q+16*q*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(80)+y*(272)+1696)+y*(y*(176)+3120)+9760)+y*(y*(y*(32)+960)+8208)+16880 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(y*(672)+1344)+y*(y*(384)+5984)+10144)+y*(y*(y*(32)+1376)+12336)+18416 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

theorem wideA1 (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) (hk : k=2*b+q-l)
    (hp : k≤4*p) (hp₁ : 3*p≤k) :
    0 < b*(4*needed k l+twinBound k p)-(k+4*l)*twiceSpare b q l := by
  have hb₀ : 0≤b := by omega
  let m := 16*b
  let u := 24*b*b-12*b*l+12*b*q
  let v := -6*b*b*b+13*b*b*l-9*b*b*q-2*b*b-11*b*l*l+2*b*l*q+b*l-5*b*q*q+b*q+7*b-3*l*q*q+3*l*q-q*q*q+q*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (2*b-l+q) (4) := by
    have := wideAQuarter hq hb hl hu
    unfold quad m u v
    grind only
  have h1 : 0 < quad m u v (2*b-l+q) (3) := by
    have := wideAThird hq hb hl hu
    unfold quad m u v
    grind only
  have hf := quad_between (x:=p) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  unfold needed twiceSpare twinBound loss
  rw [hk]
  grind only

theorem wideA2 (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) (hk : k=2*b+q-l)
    (hp : k≤4*p) (hp₁ : 4*p≤k+4*l) :
    0 < b*(4*needed k l+twinBound k p)-(k+4*l)*twiceSpare b q l := by
  have hb₀ : 0≤b := by omega
  let m := 16*b
  let u := 24*b*b-12*b*l+12*b*q
  let v := -6*b*b*b+13*b*b*l-9*b*b*q-2*b*b-11*b*l*l+2*b*l*q+b*l-5*b*q*q+b*q+7*b-3*l*q*q+3*l*q-q*q*q+q*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (2*b-l+q) (4) := by
    have := wideAQuarter hq hb hl hu
    unfold quad m u v
    grind only
  have h1 : 0 < quad m u v (2*b+3*l+q) (4) := by
    have := wideAOffset hq hb hl hu
    unfold quad m u v
    grind only
  have hf := quad_between (x:=p) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  unfold needed twiceSpare twinBound loss
  rw [hk]
  grind only

private theorem wideBQuarter (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 32*b*b*b+144*b*b*l-16*b*b*q-64*b*b-16*b*l*l+96*b*l*q-112*b*l-48*b*q*q-48*b*q+144*b+16*l*q*q-16*l*q-16*q*q*q-16*q*q+32*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 16*b
  let u := 144*b*b+96*b*q-112*b+16*q*q-16*q
  let v := 32*b*b*b-16*b*b*q-64*b*b-48*b*q*q-48*b*q+144*b-16*q*q*q-16*q*q+32*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(80)+y*(272)+1344)+y*(y*(176)+2736)+7296)+y*(y*(y*(32)+864)+6832)+12912 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(832)+y*(928)+9504)+y*(y*(320)+6944)+35328)+y*(y*(y*(32)+1152)+12624)+42352 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem wideBThird (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 20*b*b*b+64*b*b*l-16*b*b*q-30*b*b-b*l*l+50*b*l*q-66*b*l-37*b*q*q-18*b*q+81*b+12*l*q*q-12*l*q-12*q*q*q-6*q*q+18*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := b
  let u := 64*b*b+50*b*q-66*b+12*q*q-12*q
  let v := 20*b*b*b-16*b*b*q-30*b*b-37*b*q*q-18*b*q+81*b-12*q*q*q-6*q*q+18*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(10)+y*(139)+217)+y*(y*(104)+1350)+1390)+y*(y*(y*(20)+494)+3281)+2775 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(376)+y*(444)+4162)+y*(y*(168)+3292)+14860)+y*(y*(y*(20)+622)+5945)+16863 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem wideBOffset (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 32*b*b*b+208*b*b*l-16*b*b*q-64*b*b-464*b*l*l+32*b*l*q-48*b*l-48*b*q*q-48*b*q+144*b-48*l*q*q+48*l*q-16*q*q*q-16*q*q+32*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 464*b
  let u := 208*b*b+32*b*q-48*b-48*q*q+48*q
  let v := 32*b*b*b-16*b*b*q-64*b*b-48*b*q*q-48*b*q+144*b-16*q*q*q-16*q*q+32*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(80)+y*(272)+1408)+y*(y*(176)+2928)+7040)+y*(y*(y*(32)+928)+7280)+10480 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(y*(672)+928)+y*(y*(384)+5728)+6592)+y*(y*(y*(32)+1344)+11280)+10864 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

theorem wideB1 (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) (hk : k=2*b+q-l)
    (hp : k≤4*p) (hp₁ : 3*p≤k) :
    0 < b*(4*needed k l+twinBound k p)-(4*p+2)*twiceSpare b q l := by
  have hb₀ : 0≤b := by omega
  let m := 16*b
  let u := 20*b*b-20*b*l+4*b*q+4*b-4*q*q+4*q
  let v := -4*b*b*b+20*b*b*l-4*b*b*q-6*b*b-5*b*l*l+10*b*l*q-6*b*l-b*q*q-6*b*q+9*b-2*q*q+2*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (2*b-l+q) (4) := by
    have := wideBQuarter hq hb hl hu
    unfold quad m u v
    grind only
  have h1 : 0 < quad m u v (2*b-l+q) (3) := by
    have := wideBThird hq hb hl hu
    unfold quad m u v
    grind only
  have hf := quad_between (x:=p) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  unfold needed twiceSpare twinBound loss
  rw [hk]
  grind only

theorem wideB2 (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) (hk : k=2*b+q-l)
    (hp : k≤4*p) (hp₁ : 4*p≤k+4*l) :
    0 < b*(4*needed k l+twinBound k p)-(4*p+2)*twiceSpare b q l := by
  have hb₀ : 0≤b := by omega
  let m := 16*b
  let u := 20*b*b-20*b*l+4*b*q+4*b-4*q*q+4*q
  let v := -4*b*b*b+20*b*b*l-4*b*b*q-6*b*b-5*b*l*l+10*b*l*q-6*b*l-b*q*q-6*b*q+9*b-2*q*q+2*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (2*b-l+q) (4) := by
    have := wideBQuarter hq hb hl hu
    unfold quad m u v
    grind only
  have h1 : 0 < quad m u v (2*b+3*l+q) (4) := by
    have := wideBOffset hq hb hl hu
    unfold quad m u v
    grind only
  have hf := quad_between (x:=p) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  unfold needed twiceSpare twinBound loss
  rw [hk]
  grind only


end
end OddForest
