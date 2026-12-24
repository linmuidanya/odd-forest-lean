import OddForest.EndMargins

/-! Excluding the last possible cycle length by interpolating at the exact real crossover. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a b q k w p z u t d : Int}


set_option maxHeartbeats 800000

theorem Window.last_false (h : Window b q 0 w k t d) (hh : LossShape k p d)
    (hq : 3≤q) (ha : 1≤a) (hb : (a+1)*q≤b+1)
    (ht : t≤p*w) (hd : 4≤w → (2*a+2)*t≤a*k*w) (hz : 2*z≤k)
    (hpz : p≤z) (hu : u≤a*(k-2*z)) (ht' : t+u≤u*w+z) : False := by
  have hk : k=2*b+q := by simpa using h.size
  have hw := h.rows
  have hp := hh.pos
  have hs := hh.spaced
  have hf := hh.base
  unfold loss at hf
  have hb₀ : 0≤b := Int.le_of_lt h.positive
  have ho := Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤q by omega)
  have hq' : 2*q≤b+1 := by grind only
  have hw' : 4≤w := by
    apply Classical.byContradiction
    intro h'
    have h₁ := Int.mul_nonneg (show 0≤k-p-7 by omega) (show 0≤p by omega)
    have h₂ := Int.mul_nonneg (show 0≤3-w by omega) (show 0≤p by omega)
    have h₃ := h.clique
    unfold needed at h₃
    grind only
  have hV : a*k≤(2*a+2)*b := by rw [hk];grind only
  by_cases hpb : b<p
  · have h₁ := Int.mul_nonneg (show 0≤a by omega) (show 0≤q-2-(k-2*z) by omega)
    have h₂ := Int.mul_nonneg (show 0≤a*(q-2)-u by grind only)
      (show 0≤w-1 by omega)
    have hy := h.interpolate (u:=2) (v:=2*a*(q-2)) (r:=k-2*a*(q-2))
      (by have : 0≤a := by omega
          have : 0≤q-2 := by omega
          ipositivity) (by grind only) (by grind only)
    have h₃ := Int.mul_nonneg (show 0≤p-b by omega) (show 0≤k-p-b-1 by omega)
    have hy' := Int.mul_le_mul_of_nonneg_left (show b*(k-b-1)≤d by grind only) hb₀
    have := highEnd hq ha hb hk
    unfold needed twiceSpare at hy
    grind only
  have h₁ := h.unit (show 0≤p by omega) (by omega) ht
  have h₂ := h.interpolate (u:=2*a+2) (v:=a*k) (r:=0)
    (Int.mul_nonneg (by omega) (by omega)) hV (by simpa using hd hw')
  unfold needed twiceSpare at h₁ h₂
  by_cases hp' : p=2
  · subst p
    have := Int.mul_le_mul_of_nonneg_left hf hb₀
    have := smallEnd hq hq' hk
    grind only
  have h3 : 3≤p := by omega
  by_cases h4 : a=1
  · subst a
    by_cases hx : 4*p≤k
    · have h₃ := Int.mul_le_mul_of_nonneg_left (hh.fourth h3 hx) hb₀
      unfold loss at h₃
      have := quarterLow hq hq' hk (by omega : 3≤(1:Int)*p) hx
      grind only
    by_cases hy : 3*p≤k
    · rcases hh.bridge (by omega) with h₃|h₃
      · have h₄ := Int.mul_le_mul_of_nonneg_left h₃ hb₀
        unfold loss at h₄
        have := quarterA hq hq' hk (by omega : k≤4*p) hy
        grind only
      · have h₄ := Int.mul_le_mul_of_nonneg_left h₃ hb₀
        unfold loss at h₄
        have := quarterB hq hq' hk (by omega : k≤4*p) hy
        grind only
    have h₃ := Int.mul_le_mul_of_nonneg_left (hh.middle (by omega)) hb₀
    unfold loss at h₃
    have := quarterTop hq hq' hk (by omega : k≤3*p) (by omega)
    grind only
  have ha₂ : 2≤a := by omega
  by_cases hy : 3*p≤k
  · have h₃ := Int.mul_le_mul_of_nonneg_left (hh.low h3 hy) hb₀
    unfold loss at h₃
    have := thirdLow hq ha₂ hb hk (by omega : 3≤(1:Int)*p) hy
    grind only
  have h₃ := Int.mul_le_mul_of_nonneg_left (hh.middle (by omega)) hb₀
  unfold loss at h₃
  by_cases hv : (2*a+2)*p≤a*k
  · have := middleLow hq ha₂ hb hk (by omega : k≤3*p) hv
    grind only
  have := Int.mul_le_mul_of_nonneg_left h₃ (show 0≤2*a+2 by omega)
  have := middleTop hq ha₂ hb hk (by omega : a*k≤(2*a+2)*p) (by omega)
  grind only

theorem long_not_last {x : Fin n} (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (h3 : 3∉F) (hn : F.sum≤n) (hav : avoids c F) (ho : Optimal c G)
    (he : UsesColors c=forcing F n) (ht : TopSpoke G P x) (hl : P.length+2=F.sum) :
    False := by
  have hq' := (long_lower hf h3).2
  obtain ⟨hp,hy⟩ := last_active hf hn (by omega) hav ho he ht hl
  obtain ⟨a,ha,hk,hmax,hb⟩ := shortest_long hf h3
  have h₀ := cycle_window (l:=0) hf hn ((repSize ho.repr).trans he) ht.longest.1 (by omega)
  simp only [hy,Int.natCast_zero,Int.add_zero] at h₀
  have hh := ht.ends.shape hp
  obtain ⟨hz,hu⟩ := repeated_bound hav ho.repr ht.longest hl hk (by omega)
  have hb' := Int.ofNat_le.mpr hb
  have hu' := Int.ofNat_le.mpr hu
  rw [Int.natCast_mul, Int.natCast_sub hz] at hu'
  have ht' := cut_le G (X:=outside (verts P)) (Y:=verts P) (fun _ h h' => h h')
    (ht.best P ht.longest.1 rfl)
  apply h₀.last_false (a:=a) (z:=card (roots G P)) (u:=card (doubled G P)) hh
    (by omega) (by omega) (by simpa using hb')
  · simpa [Nat.mul_comm (card (outside (verts P)))] using Int.ofNat_le.mpr ht'
  · intro hw
    simpa using Int.ofNat_le.mpr (last_density hav ho.repr ht.longest.1 hl ha hk hmax (by omega))
  · omega
  · exact Int.ofNat_le.mpr (double_step G P x ht.external)
  · simpa using hu'
  · simpa using Int.ofNat_le.mpr (cut_repeated G P)

end
end OddForest
