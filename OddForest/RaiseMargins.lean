import OddForest.Borrow

/-! Exact margins before and after charging rows of large total degree. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q a k p l t w d : Int}

set_option maxHeartbeats 2800000

private theorem mid0 (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 20*b*b*b+64*b*b*l-16*b*b*q-12*b*b-b*l*l+50*b*l*q-30*b*l-37*b*q*q+18*b*q+63*b+12*l*q*q-12*l*q-12*q*q*q+12*q*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := b
  let u := 64*b*b+50*b*q-30*b+12*q*q-12*q
  let v := 20*b*b*b-16*b*b*q-12*b*b-37*b*q*q+18*b*q+63*b-12*q*q*q+12*q*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(10)+y*(139)+379)+y*(y*(104)+1458)+2920)+y*(y*(y*(20)+512)+3803)+6375 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(x*(376)+y*(444)+4396)+y*(y*(168)+3436)+16858)+y*(y*(y*(20)+640)+6539)+21111 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem mid1 (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < -36*b*b*l+36*b*b*q-121*b*l*l+194*b*l*q-6*b*l-73*b*q*q+6*b*q+63*b-12*l*q*q+12*l*q+12*q*q*q-12*q*q := by
  let x := q-5
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let m := 121*b
  let u := -36*b*b+194*b*q-6*b-12*q*q+12*q
  let v := 36*b*b*q-73*b*q*q+6*b*q+63*b+12*q*q*q-12*q*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(10)+y*(71)+311)+y*(y*(36)+694)+2224)+y*(y*(144)+1703)+4623 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(504)+y*(384)+3814)+y*(y*(72)+1367)+6951 by
      unfold quad m u v x y
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

theorem margin_mid (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2) (hk : k=2*b+q-l)
    (hp : k≤3*p) (hp₁ : 3*p≤3*b-q+l) :
    0 < b*(4*needed k l+twinBound k p)-4*p*twiceSpare b q l := by
  have hb₀ : 0≤b := by omega
  let m : Int := 16*b
  let u := 20*b*b-20*b*l+4*b*q+4*b-4*q*q+4*q
  let v := -4*b*b*b+20*b*b*l-4*b*b*q-4*b*b-5*b*l*l+10*b*l*q-2*b*l-b*q*q-2*b*q+7*b
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (2*b-l+q) (3) := by
    have := mid0 hq hb hl hu
    unfold quad m u v
    grind only
  have h1 : 0 < quad m u v (3*b+l-q) (3) := by
    have := mid1 hq hb hl hu
    unfold quad m u v
    grind only
  have hf := quad_between (x:=p) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  unfold needed twiceSpare twinBound loss
  rw [hk]
  grind only

private theorem last0 (hq : 5≤q) (ha : 2≤a) (hb : a*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < -36*b*b*l+36*b*b*q-36*b*b-121*b*l*l+194*b*l*q-98*b*l-73*b*q*q+50*b*q+59*b-12*l*q*q+12*l*q+12*q*q*q-24*q*q+12*q := by
  let z := a-2
  have hz : 0≤z := by unfold z;omega
  let x := q-5
  let y := b+1-a*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₀ := Int.mul_pos (show 0<a by omega) (show 0<q by omega)
  have hb₀ : 0≤b := by omega
  let m := 121*b
  let u := -36*b*b+194*b*q-98*b-12*q*q+12*q
  let v := 36*b*b*q-36*b*b-73*b*q*q+50*b*q+59*b+12*q*q*q-24*q*q+12*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(z*(z*(36)+71)+10)+y*(z*(72)+71)+z*(z*(468)+949)+243)+y*(y*(36)+z*(576)+594)+z*(z*(1980)+4149)+1464)+y*(y*(108)+z*(1080)+1179)+z*(z*(2700)+5895)+2583 by
      unfold quad m u v x y z
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(z*(z*(36)+192)+252)+y*(z*(72)+192)+z*(z*(360)+1619)+1858)+y*(y*(36)+z*(360)+659)+z*(z*(900)+3295)+3255 by
      unfold quad m u v x y z
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

private theorem last1 (hq : 5≤q) (ha : 2≤a) (hb : a*q≤b+1) (hl : 1≤l) (hu : l≤q-2) :
    0 < 4*a*b*l-4*a*b*q+4*a*b-2*b*b*l+2*b*b*q-2*b*b-9*b*l*l+10*b*l*q-4*b*l-b*q*q-4*b*q+9*b-2*l*q*q+2*l*q+2*q*q*q-4*q*q+2*q := by
  let z := a-2
  have hz : 0≤z := by unfold z;omega
  let x := q-5
  let y := b+1-a*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have h₀ := Int.mul_pos (show 0<a by omega) (show 0<q by omega)
  have hb₀ : 0≤b := by omega
  let m := 9*b
  let u := 4*a*b-2*b*b+10*b*q-4*b-2*q*q+2*q
  let v := -4*a*b*q+4*a*b+2*b*b*q-2*b*b-b*q*q-4*b*q+9*b+2*q*q*q-4*q*q+2*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (1) 1 := by
    rw [show quad m u v (1) 1 =
        x*(x*(x*(z*(z*(2)+7)+8)+y*(z*(4)+7)+z*(z*(22)+75)+87)+y*(y*(2)+z*(28)+48)+z*(z*(78)+265)+318)+y*(y*(6)+z*(48)+85)+z*(z*(90)+317)+399 by
      unfold quad m u v x y z
      grind only]
    ipositivity
  have h1 : 0 < quad m u v (q-2) 1 := by
    rw [show quad m u v (q-2) 1 =
        x*(x*(z*(z*(2)+16)+26)+y*(z*(4)+16)+z*(z*(16)+121)+188)+y*(y*(2)+z*(16)+49)+z*(z*(30)+209)+319 by
      unfold quad m u v x y z
      grind only]
    ipositivity
  have hf := quad_between (x:=l) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  grind only

theorem margin_last (hq : 5≤q) (ha : 2≤a) (hb : a*q≤b+1) (hl : 1≤l) (hu : l≤q-2) (hk : k=2*b+q-l)
    (hp : 3*b-q+l+1≤3*p) (hp₁ : p≤b) :
    0 < b*(4*needed k l+twinBound k p-4*a*(q-l-1+3*(p-b)))-
        2*(2*p-(q-l-1+3*(p-b)))*twiceSpare b q l := by
  have h₀ := Int.mul_pos (show 0<a by omega) (show 0<q by omega)
  have hb₀ : 0≤b := by omega
  let m : Int := 16*b
  let u := -12*a*b+26*b*b-8*b*l+16*b*q-2*b+2*q*q-2*q
  let v := 12*a*b*b+4*a*b*l-4*a*b*q+4*a*b-10*b*b*b+6*b*b*l-14*b*b*q-9*b*l*l+10*b*l*q-4*b*l-3*b*q*q-2*b*q+9*b-2*l*q*q+2*l*q+2*q*q*q-4*q*q+2*q
  have hm : 0≤m := by unfold m;ipositivity
  have h0 : 0 < quad m u v (3*b+l-q+1) (3) := by
    have := last0 hq ha hb hl hu
    unfold quad m u v
    grind only
  have h1 : 0 < quad m u v (b) (1) := by
    have := last1 hq ha hb hl hu
    unfold quad m u v
    grind only
  have hf := quad_between (x:=p) hm (by decide) (by decide) (by omega) (by omega) h0 h1
  unfold quad m u v at hf
  unfold needed twiceSpare twinBound loss
  rw [hk]
  grind only


end
end OddForest
