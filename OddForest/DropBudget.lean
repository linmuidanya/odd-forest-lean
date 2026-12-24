import OddForest.LastFalse
import OddForest.Star

/-! Deleting an actual odd component. Convex interpolation compares the clique predecessor even when the host change crosses the transition. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b a m j q : Nat} {R : List Nat} {A B U : VSet n}


def dropCost (n b a : Nat) := cover a n+(a+1)*(b-a)

theorem cover_cast (h : b≤n) :
    2*(cover b n:Int)=2*(b:Int)*n-b*(b+1:Int) := by
  have h₀ := congrArg (fun x : Nat => (x:Int)) (cover_count h)
  have h₁ := nat_double_choose (b+1)
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] at h₀ h₁
  grind only

theorem drop_linear (ha : a+j=b) (hn : m+2*a+1=n) (hj : j≤m) :
    cover j m+dropCost n b a=cover b n := by
  have h₀ := cover_cast hj
  have h₁ := cover_cast (by omega : b≤n)
  have h₂ := cover_cast (by omega : a≤n)
  have h₃ : (b:Int)=a+(j:Int) := by omega
  have h₄ : (n:Int)=m+2*(a:Int)+1 := by omega
  rw [h₃,h₄] at h₁
  rw [h₄] at h₂
  unfold dropCost
  rw [show b-a=j by omega]
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one]
  grind only

private theorem drop_interpolate {a b q j C C' B D n : Int}
    (ha : 0≤a) (hj : q-1≤j) (hq : 3≤q) (hb : b=a+j)
    (hc : 2*C=(2*b+q)*(2*b+q-1))
    (hc' : 2*C'=(2*j+q-1)*(2*j+q-2))
    (hl : 2*B=2*b*n-b*(b+1))
    (hd : 2*D=2*a*n-a*(a+1)+2*(a+1)*j) :
    C'+D ≤ max C B := by
  have hbb : 0<b := by omega
  have he : 2*(j*C+a*B-b*(C'+D))=
      b*((a+2)*j+2*q-2)-a*q*(q-1) := by
    have h₁ := congrArg (fun z => j*z) hc
    have h₂ := congrArg (fun z => b*z) hc'
    have h₃ := congrArg (fun z => a*z) hl
    have h₄ := congrArg (fun z => b*z) hd
    rw [hb] at h₁ h₂ h₃ h₄ ⊢
    grind only
  have hg : 0≤b*((a+2)*j+2*q-2)-a*q*(q-1) := by
    by_cases he' : b≥q
    · have := Int.mul_nonneg (show 0≤b-q by omega) (Int.mul_nonneg ha (show 0≤q-1 by omega))
      have := Int.mul_nonneg (show 0≤b by omega) (Int.mul_nonneg ha (show 0≤j-(q-1) by omega))
      have := Int.mul_nonneg (show 0≤b by omega) (show 0≤2*j+2*q-2 by omega)
      grind only
    have hzero : a=0 := by omega
    have := Int.mul_nonneg (show 0≤b by omega) (show 0≤2*j+2*q-2 by omega)
    rw [hzero];grind only
  have h₁ := Int.mul_le_mul_of_nonneg_left (show C≤max C B by omega) (show 0≤j by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left (show B≤max C B by omega) ha
  have h₃ := congrArg (fun x => x*max C B) hb
  have h₄ : b*(C'+D)≤b*max C B := by grind only
  exact Int.le_of_mul_le_mul_left h₄ hbb

theorem drop_clique (ha : a+j=b) (hq : 3≤q) (hj : q≤j+1) (hn : b≤n) :
    chooseTwo (2*j+q-1)+dropCost n b a ≤ max (chooseTwo (2*b+q)) (cover b n) := by
  have h₀ := nat_double_choose (2*b+q)
  have h₁ := nat_double_choose (2*j+q-1)
  rw [Int.natCast_sub (show 1≤2*j+q by omega)] at h₁
  have h₂ := cover_cast (by omega : a≤n)
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 by rfl] at h₀ h₁
  have hd : 2*(dropCost n b a:Int) =
      2*(a:Int)*n-a*(a+1:Int)+2*(a+1:Int)*j := by
    unfold dropCost
    rw [show b-a=j by omega]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind only
  have h := drop_interpolate (a:=a) (j:=j) (q:=q) (C:=chooseTwo (2*b+q))
    (C':=chooseTwo (2*j+q-1)) (by omega) (by omega) (by omega) (by omega) (by grind only)
    (by grind only) (cover_cast hn) hd
  omega

theorem drop_budget (hf : IsOddLinearForest F) (h3 : 3∉F)
    (hq : 3≤F.length) (hperm : ((2*a+1)::R).Perm F) (hn : m+2*a+1=n)
    (hm : R.sum≤m) : forcing R m + dropCost n (hubs F) a ≤ forcing F n := by
  have ht := hperm.length_eq
  have hc := hperm.sum_nat
  simp only [List.length_cons,List.sum_cons] at ht hc
  have hr : IsOddLinearForest R := ⟨by omega,fun _ h => hf.2 _ (hperm.mem_iff.mp (List.mem_cons_of_mem _ h))⟩
  have hb := hf.order
  have hb' := hr.order
  have hq' := (long_lower hr (fun h => h3 (hperm.mem_iff.mp (List.mem_cons_of_mem _ h)))).2
  have ha : a+hubs R=hubs F := by omega
  have h₀ := drop_linear ha hn (by omega)
  have h₁ := drop_clique ha hq (by omega) (by omega : hubs F≤n)
  unfold forcing target
  rw [show R.sum-2=2*hubs R+F.length-1 by omega,
    show F.sum-2=2*hubs F+F.length by omega]
  omega

end
end OddForest
