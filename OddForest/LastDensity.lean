import OddForest.ShiftGrowth

/-! Uniform spoke estimates from the shortest of the prescribed paths. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a k w z u T₀ : Nat}


theorem long_lower (hf : IsOddLinearForest F) (h3 : 3∉F) :
    (∀ k, k∈F → 5≤k) ∧ 2*F.length≤hubs F+1 := by
  have h : ∀ k, k∈F → 5≤k := by
    intro k hk
    have he : k≠3 := fun h => h3 (h ▸ hk)
    have := hf.2 k hk
    omega
  have := sumLower h
  have := hf.order
  exact ⟨h,by omega⟩

theorem shortest_long (hf : IsOddLinearForest F) (h3 : 3∉F) :
    ∃ a, 1≤a ∧ 2*a+3 ∈ F ∧ 2*a+6≤F.sum ∧ (a+1)*F.length ≤ hubs F+1 := by
  have hq := hf.1
  have hn : F≠[] := by rintro rfl;simp at hq
  let k := F.min hn
  have hk : k∈F := List.min_mem hn
  have hu : k*F.length ≤ F.sum := sumLower (fun _ h => List.min_le_of_mem h)
  have h5 := (long_lower hf h3).1 _ hk
  have hp := hf.2 k hk
  let a := (k-3)/2
  have he : k=2*a+3 := by unfold a;omega
  have hg := Nat.mul_le_mul_left k hq
  rw [Nat.mul_two] at hg
  refine ⟨a,by omega,by rwa [←he],by omega,?_⟩
  have hh := hf.order
  have h₀ : 2*((a+1)*F.length)+F.length=k*F.length := by grind
  omega

theorem spread_total (ha : 1≤a) (hw : 4≤w) (hu : u≤z)
    (he : a*z+(a+2)*u≤a*k) (ht : T₀+u≤u*w+z) :
    (2*a+2)*T₀≤a*k*w := by
  have h₁ := Nat.mul_le_mul_right w he
  have h₂ := Nat.mul_le_mul_left (2*a+2) ht
  have hm := Nat.mul_le_mul_left a hw
  have h₃ := Nat.mul_le_mul (show 2*a+2≤a*w by rw [Nat.mul_comm a 4] at hm;omega)
    (show z-u≤z-u from Nat.le_refl _)
  have h₄ := Nat.sub_add_cancel hu
  have hd : (2*a+2)*(u*w+z)+a*w*(z-u) =
      (a*z+(a+2)*u)*w+(2*a+2)*u+(2*a+2)*(z-u) := by grind
  have hh : (2*a+2)*(T₀+u)=(2*a+2)*T₀+(2*a+2)*u := Nat.mul_add _ _ _
  omega

theorem last_density (hav : avoids c F) (hr : rep c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum)
    (ha : 1≤a) (hk : 2*a+3∈F) (hmax : 2*a+6≤F.sum)
    (hw : 4≤card (outside (verts P))) :
    (2*a+2)*size (bipart G (outside (verts P)) (verts P)) ≤
      a*P.length*card (outside (verts P)) := by
  have hc := hp.1
  have h := shift_growth hp.2.1 (by omega) (by omega : 2*a+4 ≤ P.length)
    (doubled_root G P) (root_inside G P)
    (fun _ hx _ hj => three_shifts hav hr hp hl hk hmax hx hj)
  exact spread_total ha hw (cardMono (doubled_root _ _)) h (cut_repeated G P)

end
end OddForest
