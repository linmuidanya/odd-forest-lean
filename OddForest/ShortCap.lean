import OddForest.LossShape
import OddForest.RimCharge

/-! For three and four components, a shorter longest cycle must have a vertex with at least b spokes. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q l k p w t d : Int}


structure Short (b q l k : Int) : Prop where
  hubs : 2*q≤b+1
  range : (q=3 ∧ l=1) ∨ (q=4 ∧ l=1) ∨ (q=4 ∧ l=2)
  order : k+l=2*b+q

theorem Short.low (h : Short b q l k) (ht : 0≤p) (hp : 3*p≤k)
    (hd : 0≤d) (hs : 2≤p → LossShape k p d) :
    (2*max 1 p+2*l-1)*twiceSpare b q l <
      2*b*(d+needed k l)+6*b*(l-1) := by
  obtain ⟨hb,hq,hk⟩ := h
  have hx : 0≤b+1-2*q := by omega
  have h₂ := sq_pos (b+1-2*q)
  have h₃ := Int.mul_nonneg h₂ hx
  have hb' : 0≤b := by omega
  unfold twiceSpare needed
  by_cases hh : p≤1
  · rw [show max 1 p=1 by omega]
    have := Int.mul_nonneg hb' hd
    have hk₀ : k=2*b+q-l := by omega
    rw [hk₀]
    rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only
  rw [show max 1 p=p by omega]
  have hw := hs (by omega)
  by_cases hy : p=2
  · subst p
    have := Int.mul_le_mul_of_nonneg_left hw.base hb'
    unfold loss at this
    have hk₀ : k=2*b+q-l := by omega
    rw [hk₀] at this ⊢
    rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only
  let Z := twiceSpare b q l
  let K := needed k l
  let B := 2*b*k-3*b-2*Z
  let C := 2*b*K+6*b*(l-1)-(2*l-1)*Z
  have h₄ : 0<quad b B C 3 1 := by
    unfold quad B C Z K twiceSpare needed
    have hk₀ : k=2*b+q-l := by omega
    rw [hk₀]
    rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only
  have h₅ : 0<quad b B C k 3 := by
    unfold quad B C Z K twiceSpare needed
    have hk₀ : k=2*b+q-l := by omega
    rw [hk₀]
    rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only
  have h₆ := quad_between hb' (by decide) (by decide) (by omega : 3≤(1:Int)*p) hp h₄ h₅
  unfold quad B C Z K twiceSpare needed at h₆
  have h₇ := Int.mul_le_mul_of_nonneg_left (hw.low (by omega) hp) hb'
  unfold loss at h₇
  grind only

theorem Short.middle (h : Short b q l k) (hp : k<3*p) (hp' : p<b)
    (hs : LossShape k p d) : p*twiceSpare b q l < b*(d+needed k l) := by
  obtain ⟨hb,hq,hk⟩ := h
  have hx : 0≤b+1-2*q := by omega
  have h₂ := sq_pos (b+1-2*q)
  have h₃ := Int.mul_nonneg h₂ hx
  have hb' : 0≤b := by omega
  have hg : 2*(p-1)≤d-loss k p := by
    obtain ⟨r,r₁,r₂,hr,hr'⟩ := hs.gain
    rcases hr' with h₁|h₁
    · subst r
      have := Int.mul_nonneg (show 0≤p-2 by omega) (show 0≤k-2*p-4 by omega)
      grind only
    have := Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤p-1 by omega)
    grind only
  let B := b*k+b-twiceSpare b q l
  let C := b*(needed k l-2)
  have h₄ : 0<quad b B C k 3 := by
    unfold quad B C twiceSpare needed
    have hk₀ : k=2*b+q-l := by omega
    rw [hk₀]
    rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only
  have h₅ : 0<quad b B C (b-1) 1 := by
    unfold quad B C twiceSpare needed
    have hk₀ : k=2*b+q-l := by omega
    rw [hk₀]
    rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only
  have h₆ := quad_between hb' (by decide) (by decide)
    (show k≤3*p by omega) (show 1*p≤b-1 by omega) h₄ h₅
  unfold quad B C at h₆
  have h₇ := Int.mul_le_mul_of_nonneg_left hg hb'
  unfold loss at h₇
  grind only


theorem short_spokes {x : Fin n} {l : Nat} (hf : IsOddLinearForest F)
    (hq : 3≤F.length) (hq' : F.length≤4) (h3 : 3∉F)
    (hn : F.sum≤n) (hav : avoids c F) (ho : Optimal c G)
    (he : UsesColors c=forcing F n) (ht : TopSpoke G P x)
    (hl : P.length+l+2=F.sum) (h1 : 1≤l) (h2 : 2*hubs F+2≤P.length) :
    hubs F ≤ valence G (verts P) x := by
  let p := valence G (verts P) x
  let Y := outside (verts P)
  let w := card Y
  let t := size (bipart G Y (verts P)) + countIn G Y
  have h₀ := hf.order
  have h₁ := (long_lower hf h3).2
  have hr := rim_of hav ho ht.longest hl h1 (by omega)
  have hmax : ∀ v, v∉P → valence G (verts P) v≤p := ht.best P ht.longest.1 rfl
  have hw : 2≤w := by
    have := cardOutside (verts P)
    rw [cardList ht.longest.1.2.1] at this
    unfold w Y
    omega
  have h : Short (hubs F) F.length l P.length := ⟨by omega,by omega,by omega⟩
  have hwin : Window (hubs F) F.length l w P.length t (2*(missing G (verts P):Int)) := by
    simpa only [t,w,Y,Int.natCast_add] using
      cycle_window hf hn ((repSize ho.repr).trans he) ht.longest.1 hl
  have hs : 2≤(p:Int) → LossShape P.length p (2*(missing G (verts P):Int)) :=
    fun hh => ht.ends.shape (by change 2≤p;omega)
  change hubs F ≤ p
  by_cases hp : 3*p≤P.length
  · have hu := hr.edge_budget (p:=max 1 p) (fun z hz => Nat.le_trans (hmax z hz) (by omega))
      (by omega) hw
    change 2*t+3*(l-1) ≤ (2*max 1 p+2*l-1)*w at hu
    have hu' : 2*(t:Int) ≤ (2*max 1 (p:Int)+2*l-1)*w + (-(3*((l:Int)-1))) := by
      have hh := Int.ofNat_le.mpr hu
      rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_sub h1,
        Int.natCast_mul, Int.natCast_sub (show 1≤2*max 1 p+2*l by omega)] at hh
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 by rfl,show ((max 1 p:Nat):Int)=max 1 (p:Int) by omega] at hh
      omega
    have hv := hwin.interpolate (by omega) (by omega) hu'
    have := h.low (by omega : 0≤(p:Int)) (by omega) (by omega) hs
    grind only
  have hm := hr.broad_charge (p:=p) (a:=1) hmax (by omega) (by intro;omega)
  change size (bipart G Y (verts P))+1*countIn G Y≤w*p at hm
  rw [Nat.one_mul,Nat.mul_comm w] at hm
  have hm' : (t:Int)≤(p:Int)*w := by
    change t≤p*w at hm
    simpa using Int.ofNat_le.mpr hm
  apply Nat.le_of_not_gt
  intro hpb
  have hc := hwin.unit (by omega) (by omega) hm'
  have := h.middle (by omega : (P.length:Int)<3*p) (by omega) (hs (by omega))
  omega

end
end OddForest
