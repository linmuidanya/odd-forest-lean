import OddForest.LossShape

/-! Transition certificates for a longest cycle two vertices short. Each endpoint is expanded in the nonnegative parameters q−3, b+1−(a+1)q and a−1 or a−2. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a b q k p : Int}

set_option maxHeartbeats 2200000

private theorem quarterCubic (x : Int) (hx : 0≤x) :
    0 < 30*x*x*x-127*x*x-100*x+1017 := by
  by_cases h : x≤5
  · have := Int.mul_nonneg (sq_pos (x-3)) (show 0≤30*x+53 by omega)
    grind only
  have := Int.mul_nonneg (show 0≤x-5 by omega) (show 0≤30*x*x+23*x+15 by ipositivity)
  grind only

theorem smallEnd (hq : 3≤q) (hb : 2*q≤b+1) (hk : k=2*b+q) :
    0 < -2*b*b+2*b*k-4*b*q-2*q*q+2*q := by
  let x := q-3
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  rw [show -2*b*b+2*b*k-4*b*q-2*q*q+2*q =
      x*(x*(2)+y*(6)+8)+y*(y*(2)+14)+8 by
    unfold x y
    rw [hk]
    grind only]
  ipositivity

theorem quarterLow (hq : 3≤q) (hb : 2*q≤b+1) (hk : k=2*b+q)
    (hl : 3≤(1)*p) (hu : (4)*p≤k) :
    0 < -9*b*b*p+9*b*k*p-3*b*p*p-18*b*p*q-4*b*p+34*b-9*p*q*q+9*p*q := by
  let x := q-3
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let a₀ := 3*b
  let b₀ := -9*b*b+9*b*k-18*b*q-4*b-9*q*q+9*q
  let d₀ := 34*b
  have hA : 0≤a₀ := by unfold a₀;ipositivity
  have h0 : 0 < quad a₀ b₀ d₀ (3) (1) := by
    rw [show quad a₀ b₀ d₀ (3) (1) =
        x*(x*(27)+y*(81)+98)+y*(y*(27)+184)+83 by
      unfold quad a₀ b₀ d₀ x y
      rw [hk]
      grind only]
    ipositivity
  have h1 : 0 < quad a₀ b₀ d₀ (k) (4) := by
    rw [show quad a₀ b₀ d₀ (k) (4) =
        x*(x*(y*(417))+y*(y*(312)+1806))+y*(y*(y*(60)+724)+2453)+1*(30*x*x*x-127*x*x-100*x+1017) by
      unfold quad a₀ b₀ d₀ x y
      rw [hk]
      grind only]
    have := quarterCubic x hx
    ipositivity
  have hf := quad_between hA (by omega) (by omega) hl hu h0 h1
  unfold quad a₀ b₀ d₀ at hf
  grind only

theorem quarterA (hq : 3≤q) (hb : 2*q≤b+1) (hk : k=2*b+q)
    (hl : k≤(4)*p) (hu : (3)*p≤k) :
    0 < -9*b*b*k+42*b*k*p-18*b*k*q+3*b*k-36*b*p*p-28*b*p+136*b-9*k*q*q+9*k*q := by
  let x := q-3
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let a₀ := 36*b
  let b₀ := 42*b*k-28*b
  let d₀ := -9*b*b*k-18*b*k*q+3*b*k+136*b-9*k*q*q+9*k*q
  have hA : 0≤a₀ := by unfold a₀;ipositivity
  have h0 : 0 < quad a₀ b₀ d₀ (k) (4) := by
    rw [show quad a₀ b₀ d₀ (k) (4) =
        x*(x*(y*(1668))+y*(y*(1248)+7224))+y*(y*(y*(240)+2896)+9812)+4*(30*x*x*x-127*x*x-100*x+1017) by
      unfold quad a₀ b₀ d₀ x y
      rw [hk]
      grind only]
    have := quarterCubic x hx
    ipositivity
  have h1 : 0 < quad a₀ b₀ d₀ (k) (3) := by
    rw [show quad a₀ b₀ d₀ (k) (3) =
        x*(x*(x*(855)+y*(1962)+5568)+y*(y*(1143)+9135)+14265)+y*(y*(y*(198)+2721)+11793)+14232 by
      unfold quad a₀ b₀ d₀ x y
      rw [hk]
      grind only]
    ipositivity
  have hf := quad_between hA (by omega) (by omega) hl hu h0 h1
  unfold quad a₀ b₀ d₀ at hf
  grind only

theorem quarterB (hq : 3≤q) (hb : 2*q≤b+1) (hk : k=2*b+q)
    (hl : k≤(4)*p) (hu : (3)*p≤k) :
    0 < -9*b*b*k-6*b*k*k+84*b*k*p-18*b*k*q+b*k-108*b*p*p-20*b*p+144*b-9*k*q*q+9*k*q := by
  let x := q-3
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let a₀ := 108*b
  let b₀ := 84*b*k-20*b
  let d₀ := -9*b*b*k-6*b*k*k-18*b*k*q+b*k+144*b-9*k*q*q+9*k*q
  have hA : 0≤a₀ := by unfold a₀;ipositivity
  have h0 : 0 < quad a₀ b₀ d₀ (k) (4) := by
    rw [show quad a₀ b₀ d₀ (k) (4) =
        x*(x*(y*(1668))+y*(y*(1248)+7224)+256)+y*(y*(y*(240)+2896)+9940)+640+4*(30*x*x*x-127*x*x-100*x+1017) by
      unfold quad a₀ b₀ d₀ x y
      rw [hk]
      grind only]
    have := quarterCubic x hx
    ipositivity
  have h1 : 0 < quad a₀ b₀ d₀ (k) (3) := by
    rw [show quad a₀ b₀ d₀ (k) (3) =
        x*(x*(x*(855)+y*(1962)+5628)+y*(y*(1143)+9189)+14715)+y*(y*(y*(198)+2733)+12003)+14982 by
      unfold quad a₀ b₀ d₀ x y
      rw [hk]
      grind only]
    ipositivity
  have hf := quad_between hA (by omega) (by omega) hl hu h0 h1
  unfold quad a₀ b₀ d₀ at hf
  grind only

theorem quarterTop (hq : 3≤q) (hb : 2*q≤b+1) (hk : k=2*b+q)
    (hl : k≤(3)*p) (hu : (1)*p≤b) :
    0 < -2*b*b*k+12*b*k*p-4*b*k*q-6*b*k-16*b*p*p+8*b*p+32*b-2*k*q*q+2*k*q := by
  let x := q-3
  let y := b+1-2*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  have hb₀ : 0≤b := by omega
  let a₀ := 16*b
  let b₀ := 12*b*k+8*b
  let d₀ := -2*b*b*k-4*b*k*q-6*b*k+32*b-2*k*q*q+2*k*q
  have hA : 0≤a₀ := by unfold a₀;ipositivity
  have h0 : 0 < quad a₀ b₀ d₀ (k) (3) := by
    rw [show quad a₀ b₀ d₀ (k) (3) =
        x*(x*(x*(190)+y*(436)+1064)+y*(y*(254)+1874)+2318)+y*(y*(y*(44)+570)+2238)+2116 by
      unfold quad a₀ b₀ d₀ x y
      rw [hk]
      grind only]
    ipositivity
  have h1 : 0 < quad a₀ b₀ d₀ (b) (1) := by
    rw [show quad a₀ b₀ d₀ (b) (1) =
        x*(x*(x*(22)+y*(48)+132)+y*(y*(26)+218)+306)+y*(y*(y*(4)+62)+274)+284 by
      unfold quad a₀ b₀ d₀ x y
      rw [hk]
      grind only]
    ipositivity
  have hf := quad_between hA (by omega) (by omega) hl hu h0 h1
  unfold quad a₀ b₀ d₀ at hf
  grind only

theorem thirdLow (hq : 3≤q) (ha : 2≤a) (hb : (a+1)*q≤b+1) (hk : k=2*b+q)
    (hl : 3≤(1)*p) (hu : (3)*p≤k) :
    0 < -2*b*b*p+2*b*k*p-b*p*p-4*b*p*q-b*p+8*b-2*p*q*q+2*p*q := by
  let x := q-3
  let y := b+1-(a+1)*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let z := a-2
  have hz : 0≤z := by unfold z;omega
  have ha₀ : 0≤a := by omega
  have hb₀ : 0≤b := by have := Int.mul_pos (show 0<a+1 by omega) (show 0<q by omega);omega
  let a₀ := b
  let b₀ := -2*b*b+2*b*k-4*b*q-b-2*q*q+2*q
  let d₀ := 8*b
  have hA : 0≤a₀ := by unfold a₀;ipositivity
  have h0 : 0 < quad a₀ b₀ d₀ (3) (1) := by
    rw [show quad a₀ b₀ d₀ (3) (1) =
        x*(x*(z*(z*(6)+30)+30)+y*(z*(12)+30)+z*(z*(36)+164)+144)+y*(y*(6)+z*(36)+74)+z*(z*(54)+222)+172 by
      unfold quad a₀ b₀ d₀ x y z
      rw [hk]
      grind only]
    ipositivity
  have h1 : 0 < quad a₀ b₀ d₀ (k) (3) := by
    rw [show quad a₀ b₀ d₀ (k) (3) =
        x*(x*(x*(z*(z*(z*(8)+62)+137)+63)+y*(z*(z*(24)+124)+137)+z*(z*(z*(72)+528)+1082)+409)+y*(y*(z*(24)+62)+z*(z*(144)+684)+671)+z*(z*(z*(216)+1494)+2901)+1058)+y*(y*(y*(8)+z*(72)+156)+z*(z*(216)+936)+888)+z*(z*(z*(216)+1404)+2664)+1108 by
      unfold quad a₀ b₀ d₀ x y z
      rw [hk]
      grind only]
    ipositivity
  have hf := quad_between hA (by omega) (by omega) hl hu h0 h1
  unfold quad a₀ b₀ d₀ at hf
  grind only

theorem middleLow (hq : 3≤q) (ha : 2≤a) (hb : (a+1)*q≤b+1) (hk : k=2*b+q)
    (hl : k≤(3)*p) (hu : (2*a+2)*p≤a*k) :
    0 < -2*b*b*p+3*b*k*p-2*b*k-4*b*p*p-4*b*p*q+4*b*p+8*b-2*p*q*q+2*p*q := by
  let x := q-3
  let y := b+1-(a+1)*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let z := a-2
  have hz : 0≤z := by unfold z;omega
  have ha₀ : 0≤a := by omega
  have hb₀ : 0≤b := by have := Int.mul_pos (show 0<a+1 by omega) (show 0<q by omega);omega
  let a₀ := 4*b
  let b₀ := -2*b*b+3*b*k-4*b*q+4*b-2*q*q+2*q
  let d₀ := -2*b*k+8*b
  have hA : 0≤a₀ := by unfold a₀;ipositivity
  have h0 : 0 < quad a₀ b₀ d₀ (k) (3) := by
    rw [show quad a₀ b₀ d₀ (k) (3) =
        x*(x*(x*(z*(z*(z*(8)+62)+137)+63)+y*(z*(z*(24)+124)+137)+z*(z*(z*(72)+522)+1043)+346)+y*(y*(z*(24)+62)+z*(z*(144)+672)+632)+z*(z*(z*(216)+1458)+2679)+719)+y*(y*(y*(8)+z*(72)+150)+z*(z*(216)+900)+783)+z*(z*(z*(216)+1350)+2349)+652 by
      unfold quad a₀ b₀ d₀ x y z
      rw [hk]
      grind only]
    ipositivity
  have h1 : 0 < quad a₀ b₀ d₀ (a*k) (2*a+2) := by
    rw [show quad a₀ b₀ d₀ (a*k) (2*a+2) =
        x*(x*(x*(z*(z*(z*(z*(4)+46)+196)+366)+252)+y*(z*(z*(z*(24)+210)+598)+548)+z*(z*(z*(z*(36)+382)+1470)+2404)+1384)+y*(y*(z*(z*(36)+196)+248)+z*(z*(z*(144)+1164)+3036)+2528)+z*(z*(z*(z*(108)+1082)+3876)+5762)+2876)+y*(y*(y*(z*(16)+32)+z*(z*(108)+524)+600)+z*(z*(z*(216)+1634)+3998)+3132)+z*(z*(z*(z*(108)+1050)+3658)+5308)+2608 by
      unfold quad a₀ b₀ d₀ x y z
      rw [hk]
      grind only]
    ipositivity
  have hf := quad_between hA (by omega) (by omega) hl hu h0 h1
  unfold quad a₀ b₀ d₀ at hf
  grind only

theorem middleTop (hq : 3≤q) (ha : 2≤a) (hb : (a+1)*q≤b+1) (hk : k=2*b+q)
    (hl : a*k≤(2*a+2)*p) (hu : (1)*p≤b) :
    0 < -2*a*b*b*k+6*a*b*k*p-4*a*b*k*q-2*a*b*k-8*a*b*p*p+4*a*b*p+16*a*b-2*a*k*q*q+2*a*k*q+6*b*k*p-4*b*k-8*b*p*p+4*b*p+16*b := by
  let x := q-3
  let y := b+1-(a+1)*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let z := a-2
  have hz : 0≤z := by unfold z;omega
  have ha₀ : 0≤a := by omega
  have hb₀ : 0≤b := by have := Int.mul_pos (show 0<a+1 by omega) (show 0<q by omega);omega
  let a₀ := 8*a*b+8*b
  let b₀ := 6*a*b*k+4*a*b+6*b*k+4*b
  let d₀ := -2*a*b*b*k-4*a*b*k*q-2*a*b*k+16*a*b-2*a*k*q*q+2*a*k*q-4*b*k+16*b
  have hA : 0≤a₀ := by unfold a₀;ipositivity
  have h0 : 0 < quad a₀ b₀ d₀ (a*k) (2*a+2) := by
    rw [show quad a₀ b₀ d₀ (a*k) (2*a+2) =
        x*(x*(x*(z*(z*(z*(z*(z*(8)+116)+668)+1908)+2700)+1512)+y*(z*(z*(z*(z*(48)+564)+2456)+4684)+3288)+z*(z*(z*(z*(z*(72)+980)+5232)+13628)+17192)+8304)+y*(y*(z*(z*(z*(72)+608)+1672)+1488)+z*(z*(z*(z*(288)+3192)+13056)+23272)+15168)+z*(z*(z*(z*(z*(216)+2812)+14244)+34780)+40324)+17256)+y*(y*(y*(z*(z*(32)+160)+192)+z*(z*(z*(216)+1696)+4344)+3600)+z*(z*(z*(z*(432)+4564)+17800)+30252)+18792)+z*(z*(z*(z*(z*(216)+2748)+13616)+32564)+37064)+15648 by
      unfold quad a₀ b₀ d₀ x y z
      rw [hk]
      grind only]
    ipositivity
  have h1 : 0 < quad a₀ b₀ d₀ (b) (1) := by
    rw [show quad a₀ b₀ d₀ (b) (1) =
        x*(x*(x*(z*(z*(2)+18)+38)+y*(z*(z*(4)+36)+80)+z*(z*(12)+110)+230)+y*(y*(z*(8)+34)+z*(z*(24)+194)+388)+z*(z*(34)+284)+556)+y*(y*(y*(4)+z*(24)+86)+z*(z*(36)+274)+512)+z*(z*(48)+332)+568 by
      unfold quad a₀ b₀ d₀ x y z
      rw [hk]
      grind only]
    ipositivity
  have hf := quad_between hA (by omega) (by omega) hl hu h0 h1
  unfold quad a₀ b₀ d₀ at hf
  grind only

theorem highEnd (hq : 3≤q) (ha : 1≤a) (hb : (a+1)*q≤b+1) (hk : k=2*b+q) :
    0 < -a*b*b*q+2*a*b*b-2*a*b*q*q+7*a*b*q-6*a*b-a*q*q*q+3*a*q*q-2*a*q-b*b*b+b*b*k-b*b-b*k+4*b := by
  let x := q-3
  let y := b+1-(a+1)*q
  have hx : 0≤x := by unfold x;omega
  have hy : 0≤y := by unfold y;omega
  let z := a-1
  have hz : 0≤z := by unfold z;omega
  have ha₀ : 0≤a := by omega
  have hb₀ : 0≤b := by have := Int.mul_pos (show 0<a+1 by omega) (show 0<q by omega);omega
  rw [show -a*b*b*q+2*a*b*b-2*a*b*q*q+7*a*b*q-6*a*b-a*q*q*q+3*a*q*q-2*a*q-b*b*b+b*b*k-b*b-b*k+4*b =
      x*(x*(x*(z+3)+y*(z*(z+6)+10)+z*(z*(z*(2)+13)+30)+28)+y*(y*(z*(2)+6)+z*(z*(10)+45)+50)+z*(z*(z*(12)+68)+126)+85)+y*(y*(y+z*(8)+14)+z*(z*(21)+71)+63)+z*(z*(z*(18)+87)+143)+84 by
    unfold x y z
    rw [hk]
    grind only]
  ipositivity


end
end OddForest
