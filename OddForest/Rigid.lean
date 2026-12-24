import OddForest.ShortCap
import OddForest.FullRows
import OddForest.StrictCut

/-! The case of b spokes. Deletion uses a complete cut with the order of the actual shortest component. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q k t w l u c₀ r d a : Int}


theorem saturated_false (hb : 2*q≤b+1) (hq : q=l+2 ∨ q=l+3) (hl₀ : 1≤l) (hs : Window b q l w k t d)
    (hp : LossShape k b d) (ht₀ : t≤w*b) (ht : w+r*t≤u+r*(w*b)) (hu : u≤a) (ha₀ : 0≤a) (ha : a*q≤b+1)
    (hr : r=4-(q-l)) : False := by
  subst r
  have hk := hs.size
  have hw := hs.rows
  have hl := hs.clique
  have hv := hs.linear
  unfold needed at hl hv
  unfold twiceSpare at hv
  have hg : b*(b+(q-l)-1)+(q-l)*(b-2)≤d := by
    obtain ⟨z,hz,hz',h₁,h₂⟩ := hp.gain
    unfold loss at h₁ h₂
    rw [show k=2*b+(q-l) by omega] at h₁ h₂
    by_cases hx : z=2
    · rw [hx] at h₁
      grind only
    have h₃ := h₂.resolve_left hx
    have := Int.mul_nonneg (show 0≤z-(q-l) by omega) (show 0≤b-1 by omega)
    grind only
  have hx : w≤a+4 := by
    have h0 : k=2*b+q-l := by omega
    rw [h0] at hv
    rcases hq with rfl|rfl <;> grind only
  have h₁ : 2*w≤b+7 := by
    have := Int.mul_nonneg ha₀ (show 0≤q-3 by omega)
    grind only
  have h₂ := Int.mul_le_mul_of_nonneg_left h₁ (show 0≤b by omega)
  rw [show k=2*b+q-l by omega] at hl
  have := Int.mul_nonneg (show 0≤b by omega) (show 0≤l-1 by omega)
  have := Int.mul_nonneg (show 0≤l by omega) (show 0≤l-1 by omega)
  rcases hq with rfl|rfl <;> grind only


theorem saturated_exclusion {x : Fin n} {l a : Nat} (hf : IsOddLinearForest F)
    (h3 : 3∉F) (hn : F.sum≤n) (hav : avoids c F) (ho : Optimal c G)
    (he : UsesColors c=forcing F n) (ht : TopSpoke G P x)
    (hl : P.length+l+2=F.sum) (h1 : 1≤l)
    (hq : F.length=l+2 ∨ F.length=l+3)
    (hcut : ForbidsCut G a (hubs F)) (ha₀ : 2≤a) (ha : a*F.length≤hubs F+1)
    (hx : valence G (verts P) x=hubs F) : False := by
  let b := hubs F
  let Y := outside (verts P)
  let r := 4-(F.length-l)
  have h₀ := hf.order
  have h₁ := (long_lower hf h3).2
  have hb : b=hubs F := rfl
  have hr : r=4-(F.length-l) := rfl
  have hp : 5≤b := by omega
  have hmax : ∀ y, y∉P → valence G (verts P) y≤b := by
    rw [hb,←hx]
    exact ht.best P ht.longest.1 rfl
  have h := rim_of hav ho ht.longest hl h1 (by omega)
  have r₀ : (r=1 ∧ F.length=l+3) ∨ (r=2 ∧ F.length=l+2) := by omega
  have hcharge := h.broad_charge (a:=1) hmax (by omega) (by intro;omega)
  rw [Nat.one_mul] at hcharge
  obtain ⟨U,hi,hgood,hu⟩ := h.isolated hmax (r:=r) (by omega) (by
    intro y hy z hz had
    have := adjacent_bound ht.longest hy hz had
    have := adjacent_bound ht.longest hz hy (adjSym had)
    rcases r₀ with ⟨h',_⟩|⟨h',_⟩ <;> rw [h'] <;> omega) (by
    intro y hy
    by_cases hm : 0<valence G (verts P) y
    · have hv : 4*valence G (verts P) y ≤ P.length := Nat.le_of_not_gt
        (fun hg => hy.2 ⟨hy.1,hm,Or.inr hg⟩)
      rcases r₀ with ⟨h',_⟩|⟨h',_⟩ <;> rw [h'] <;> omega
    rcases r₀ with ⟨h',_⟩|⟨h',_⟩ <;> rw [h'] <;> omega)
  have hcard := ht.reserve_card
  have hU : card U≤a := by
    apply hcut.cyclic (A:=reserveSide G P x) (r:=F.length-l) ht.longest ha₀
      (fun _ h => h.1) (by omega) hi (fun y hy => Nat.le_of_eq ((hgood _ hy).2.trans hb))
    · intro y hy
      have hm := (hgood _ hy).1
      rw [ht.reserve_degree (hi y hy) (by omega)]
      omega
    rcases hq with hq|hq
    · rw [show F.length-l=2 by omega]
      have hh := Nat.mul_le_mul_left a (show 3≤F.length by omega)
      omega
    rw [show F.length-l=3 by omega]
    have hh := Nat.mul_le_mul_left a (show 4≤F.length by omega)
    omega
  have hw := cycle_window hf hn ((repSize ho.repr).trans he) ht.longest.1 hl
  have hg := ht.ends.shape (by omega)
  rw [hx] at hg
  exact saturated_false (by omega) (by omega) (by omega) hw hg
    (by simpa [b] using Int.ofNat_le.mpr hcharge) (r:=r)
    (by simpa [b] using Int.ofNat_le.mpr hu) (a:=a) (by omega) (by omega)
    (by simpa using Int.ofNat_le.mpr ha) (by omega)


def ShorterClassified (F : List Nat) (n : Nat) : Prop :=
  ∀ a R, 2≤a → ((2*a+1)::R).Perm F →
    antiRamsey (n-(2*a+1)) R = target R (n-(2*a+1))

theorem small_reduction {x : Fin n} (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (hq₄ : F.length≤4) (h3 : 3∉F) (hn : F.sum≤n) (hav : avoids c F)
    (ho : Optimal c G) (he : UsesColors c=forcing F n) (ht : TopSpoke G P x)
    (hpre : ShorterClassified F n) :
    valence G (verts P) x=hubs F+1 ∧
    (P.length=2*hubs F+2 ∨ P.length=2*hubs F+3) ∧ P.length+3≤F.sum := by
  have h₀ := hf.order
  have h₁ := (long_lower hf h3).2
  obtain ⟨hl,hu⟩ := cycle_range hf hn (Or.inl (by omega)) hav ho ((repSize ho.repr).trans he)
    ht.longest
  have he' : P.length+2 ≠ F.sum := long_not_last hf hq h3 hn hav ho he ht
  let l := F.sum-P.length-2
  have hl' : P.length+l+2=F.sum := by unfold l;omega
  have hs := short_spokes hf hq hq₄ h3 hn hav ho he ht hl' (by omega) hl
  have hp := ht.ends.spaced
  refine ⟨?_,by omega,by omega⟩
  by_cases hx : valence G (verts P) x=hubs F
  · obtain ⟨a,ha,hk,_,hbound⟩ := shortest_long hf h3
    let R := F.erase (2*a+3)
    have hperm : ((2*(a+1)+1)::R).Perm F := by
      rw [show 2*(a+1)+1=2*a+3 by omega]
      exact (List.perm_cons_erase hk).symm
    have hcut := forbids_cut hf h3 hq hn (by omega : 2≤a+1) hperm hav ho.repr
      ((repSize ho.repr).trans he) (hpre (a+1) _ (by omega) hperm)
    exact False.elim (saturated_exclusion hf h3 hn hav ho he ht hl' (by omega) (by omega)
      hcut (by omega) hbound hx)
  omega

end
end OddForest
