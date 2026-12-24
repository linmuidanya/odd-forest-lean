import OddForest.Screen
import OddForest.ShortCap

/-! At the maximum possible spoke count there are enough retained rows. Both host inequalities are kept in the deficit test. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q l δ k w d t y u e r z h : Int}


structure SideData (b q l δ k w d t y u e r z h : Int) : Prop where
  short : Short b q l k
  delta : δ=q-l-2
  win : Window b q l w k (t+y) d
  shape : LossShape k (b+1) d
  order : w=u+r+e
  nat : 0≤r ∧ 0≤e
  budget : (l=1 → z=δ+1) ∧ (l=2 → 4*z≤k)
  cross : 3*t+3*e*(b+1) ≤ 3*u*(b+1)+2*k*e+3*r*z
  drop : t≤h+k/3*e+r*z
  insideY : 2*y≤2*e+(l+1)*r

def sideRate (b k l : Int) := if l=1 then 4*k+6-6*(b+1) else 3*(b+1)+9

theorem SideData.spread (h₀ : SideData b q l δ k w d t y u e r z h) :
    u≥4 := by
  have hb := h₀.short.hubs
  have hq := h₀.short.range
  have hk := h₀.short.order
  have hδ := h₀.delta
  have hcross := h₀.cross
  have hy := h₀.insideY
  have hw := h₀.order
  obtain ⟨hr,he⟩ := h₀.nat
  obtain ⟨hz,hz'⟩ := h₀.budget
  apply Int.le_of_not_gt
  intro hu
  let V := sideRate b k l
  have hv : 0≤V ∧ V≤6*b := by unfold V sideRate;split <;> omega
  have hl : 6*(t+y)≤V*w+3*(6*(b+1)-V) := by
    have h₁ := Int.mul_nonneg (show 0≤6*(b+1)-V by omega) (show 0≤3-u by omega)
    have h₂ : 6*z+3*(l+1)≤V := by unfold V sideRate;split <;> omega
    have h₃ : 4*k+6-6*(b+1)≤V := by unfold V sideRate;split <;> omega
    have h₄ := Int.mul_le_mul_of_nonneg_left h₂ hr
    have h₅ := Int.mul_le_mul_of_nonneg_left h₃ he
    rw [hw]
    grind only
  have hl' := h₀.win.interpolate hv.1 hv.2 hl
  have hg : (b+1)*(k-b-2)+(b-1)*δ ≤ d := by
    obtain ⟨j,hj,hj',h₁,h₂⟩ := h₀.shape.gain
    have := h₀.shape.base
    unfold loss at this h₁ h₂
    rcases h₂ with hj|hj
    · rw [hj] at h₁
      rw [show k=2*b+2+δ by omega] at h₁ ⊢
      grind only
    have := Int.mul_nonneg (show 0≤b by omega) (show 0≤j-δ by omega)
    grind only
  have h₁ := Int.mul_le_mul_of_nonneg_left hg (show 0≤6*b by omega)
  have hx : 0≤b+1-2*q := by omega
  have h₂ := sq_pos (b+1-2*q)
  have h₃ := Int.mul_nonneg h₂ hx
  unfold V sideRate twiceSpare needed at hl'
  rw [show k=2*b+q-l by omega] at h₁ hl'
  rw [hδ] at h₁
  rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hl' <;> grind only

theorem SideData.cost (h₀ : SideData b q l δ k w d t y u e r z h) :
    t+y+(q-3)*(w-u)≤h+b*(w-u) := by
  have hb := h₀.short.hubs
  have hq := h₀.short.range
  have hk := h₀.short.order
  have hδ := h₀.delta
  have hdrop := h₀.drop
  have hy := h₀.insideY
  have hw := h₀.order
  obtain ⟨hr,he⟩ := h₀.nat
  obtain ⟨hz,hz'⟩ := h₀.budget
  have h₁ : k/3+1+(q-3)≤b := by omega
  have h₂ : 2*z+(l+1)+2*(q-3)≤2*b := by omega
  have h₃ := Int.mul_le_mul_of_nonneg_left h₁ he
  have h₄ := Int.mul_le_mul_of_nonneg_left h₂ hr
  rw [hw]
  grind only


theorem SideData.capacity {m M : Int} (h₀ : SideData b q l δ k w d t y u e r z h)
    (hm : m=b+1+δ+u)
    (hD : 2*M+k*(k-1)+2*h ≤ d+(b+1)*b+2*δ+2*(b+1)*m) :
    b+q+1≤m ∧ M+1≤m ∧ (m≤b+q+2 → M+2≤m) ∧
      (m=b+q+1 → 2*M<m) := by
  have hb := h₀.short.hubs
  have hq := h₀.short.range
  have hk := h₀.short.order
  have hδ := h₀.delta
  have hw : u≤w := by have := h₀.order;have := h₀.nat;omega
  have hc := h₀.win.clique
  have hl := h₀.win.linear
  have he := h₀.cost
  have hu := h₀.spread
  unfold needed twiceSpare at *
  have hk' : k=2*b+q-l := by omega
  rw [hk'] at hD hl hc
  have h₁ : M+(q-3)*(w-u) ≤ m-2+δ := by
    rw [hm] at hD ⊢
    rw [hδ] at hD ⊢
    grind only
  have h₂ : 2*M+2*(q-3)*(w-u)+twiceSpare b q l ≤ 2*m-4+2*δ+2*b*w := by
    unfold twiceSpare
    rw [hm] at hD ⊢
    rw [hδ] at hD ⊢
    grind only
  have hi := Int.mul_nonneg (show 0≤q-3 by omega) (show 0≤w-u by omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · intro hh
    apply Int.le_of_not_gt
    intro hj
    have hq' : q=4 := by omega
    have hl' : l=1 := by omega
    subst q;subst l
    have hw' : w≤4 := by omega
    have := Int.mul_nonneg (show 0≤b by omega) (show 0≤4-w by omega)
    have := sq_pos b
    unfold twiceSpare at h₂
    grind only
  intro h'
  have hq' : q=4 := by omega
  have hl' : l=2 := by omega
  subst q;subst l
  apply Int.lt_of_not_ge
  intro hj
  have hw' : 2*w≤b+9 := by omega
  have := Int.mul_nonneg (show 0≤b by omega) (show 0≤b+9-2*w by omega)
  unfold twiceSpare at h₂
  grind only


theorem Screen.compare {x : Fin n} {U : VSet n} {l δ r e b : Nat}
    (hs : Screen G P U l δ r e) (ht : TopSpoke G P x)
    (hf : IsOddLinearForest F) (h₃ : 3≤F.length) (h₄ : F.length≤4)
    (h₀ : 3∉F) (hn : F.sum≤n) (he : size G=forcing F n)
    (hl : P.length+l+2=F.sum) (h₁ : 1≤l)
    (hb : b=hubs F) (hx : valence G (verts P) x=b+1) (hk : P.length=2*(b+1)+δ) (hδ : δ≤1) :
    SideData b F.length l δ P.length (card (outside (verts P))) (2*(missing G (verts P):Int))
      (size (bipart G (outside (verts P)) (verts P))) (countIn G (outside (verts P)))
      (card U) e r (if l=1 then (δ:Int)+1 else (P.length:Int)/4)
      (mass U (valence G (verts P))) := by
  have h := hf.order
  have hlow := (long_lower hf h₀).2
  have hg := ht.ends.shape (by omega)
  rw [hx,Int.natCast_add,Int.natCast_one] at hg
  have hwin := cycle_window hf hn he ht.longest.1 hl
  rw [←hb] at hwin
  refine ⟨⟨by omega,by omega,by omega⟩,by omega,hwin,hg,by have := hs.count;omega,
    by omega,⟨by intro;split <;> omega,by intro;split <;> omega⟩,?_,?_,?_⟩
  · have htotal := hs.total (b+1) (by rw [←hx];exact ht.best P ht.longest.1 rfl)
    split <;> simp_all only [ite_true,ite_false]
    all_goals simpa using Int.ofNat_le.mpr htotal
  · have hcost := hs.cut
    split <;> simp_all only [ite_true,ite_false]
    all_goals simpa using Int.ofNat_le.mpr hcost
  simpa using Int.ofNat_le.mpr hs.outer

end
end OddForest
