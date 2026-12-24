import OddForest.Projection

/-! A division-free tangent to the low-degree projection inequality. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {l t : Nat} {A B I H : VSet n} {U : VSet n} {d r : Nat}


theorem mass_nothing (f : Fin n → Nat) (he : card A=0) : mass A f=0 := by
  unfold mass
  rw [List.eq_nil_of_length_eq_zero (show (vertices A).length=0 from he)]
  rfl

theorem mass_swap (A B : VSet n) (f : Fin n → Fin n → Nat) :
    mass A (fun x => mass B (f x))=mass B (fun y => mass A (fun x => f x y)) := by
  by_cases h : 0<card A
  · obtain ⟨x,hx⟩ := cardPos h
    rw [mass_remove _ hx,mass_swap (without A x) B f]
    exact (mass_add (fun y _ => mass_remove (fun u => f u y) hx)).symm
  have he : card A=0 := by omega
  rw [mass_nothing _ he,mass_eq (g:=fun _ => 0) (fun _ _ => mass_nothing _ he),mass_const]
  simp
termination_by card A
decreasing_by have := removeOneCard hx;omega

theorem mass_gate (A B : VSet n) (f : Fin n → Nat) :
    mass A (fun x => if B x then f x else 0)=mass (meet A B) f := by
  rw [mass_meet A B]
  have h₁ : mass (meet A B) (fun x => if B x then f x else 0)=mass (meet A B) f :=
    mass_eq (fun _ h => ite_eq_left h.2)
  have h₂ : mass (diff A B) (fun x => if B x then f x else 0)=0 := by
    rw [mass_eq (g:=fun _ => 0) (fun _ h => ite_eq_right h.2),mass_const,Nat.mul_zero]
  rw [h₁,h₂,Nat.add_zero]

theorem cross_weight (G : Graph n) (U A : VSet n) (f : Fin n → Nat) :
    mass U (fun x => mass (contacts G A x) f)=mass A (fun z => valence G U z*f z) := by
  let p (x z : Fin n) := if adj G x z then f z else 0
  have hx (x : Fin n) : mass A (p x)=mass (contacts G A x) f :=
    mass_gate A (fun z => adj G x z) f
  have hz (z : Fin n) : mass U (fun x => p x z)=valence G U z*f z := by
    have h : ∀ x, U x → p x z=(if adj G z x then f z else 0) := by
      intro x _
      unfold p
      rw [show adj G x z=adj G z x from propext ⟨adjSym,adjSym⟩]
    rw [mass_eq h,mass_gate U (fun x => adj G z x) (fun _ => f z),mass_const]
    rfl
  rw [←mass_eq (A:=U) (f:=fun x => mass A (p x)) (fun x _ => hx x),mass_swap]
  exact mass_eq (fun z _ => hz z)

theorem cross_total (G : Graph n) (U A : VSet n) :
    mass U (valence G A)=mass A (valence G U) := by
  have h := cross_weight G U A (fun _ => 1)
  simp only [mass_const,Nat.mul_one] at h
  exact h

def partners (G : Graph n) (U A : VSet n) (x : Fin n) :=
  fun y => U y ∧ y≠x ∧ 2≤card (joint G A x y)

theorem joint_comm (G : Graph n) (A : VSet n) (x y : Fin n) :
    joint G A x y=joint G A y x := meet_comm _ _

theorem Projected.one (h : Projected G U A) (hx : U x) :
    card (partners G U A x)≤1 := by
  apply Nat.le_of_not_gt
  intro hh
  obtain ⟨y,z,hy,hz,hne⟩ := twoIn hh
  have hj := hy.2.2
  rw [joint_comm] at hj
  exact hne (h x hx _ hy.1 _ hz.1 hy.2.1 (Ne.symm hz.2.1) hj hz.2.2)

theorem Projected.row (h : Projected G U A) (hx : U x) :
    mass (contacts G A x) (valence G U) ≤
      card U-1+2*valence G A x := by
  let B := diff (without U x) (partners G U A x)
  have hm : mass (contacts G A x) (valence G B)≤card U-1 := by
    rw [cross_total]
    have h₁ := removeOneCard hx
    have h₂ : card B≤card (without U x) := cardMono (fun _ h => h.1)
    have h₃ : ∀ y, B y → valence G (contacts G A x) y≤1 := by
      intro y hy
      apply Nat.le_of_not_gt
      intro hn
      have he : contacts G (contacts G A x) y=joint G A x y := by
        funext z; unfold joint meet contacts;grind
      apply hy.2
      refine ⟨hy.1.1,hy.1.2,?_⟩
      rw [←he]
      exact hn
    have := mass_le h₃
    rw [Nat.mul_one] at this
    omega
  have h₀ : ∀ z,contacts G A x z → valence G U z ≤ valence G B z+2 := by
    intro z _
    have h₁ := valence_remove G U x z
    have h₂ := card_meet (contacts G (without U x) z) (partners G U A x)
    have h₃ := h.one hx
    have h₄ := cardMono (show inside (meet (contacts G (without U x) z) (partners G U A x))
      (partners G U A x) from fun _ h => h.2)
    have h₅ := cardMono (show inside (diff (contacts G (without U x) z) (partners G U A x))
      (contacts G B z) from fun _ hh => ⟨⟨hh.1.1,hh.2⟩,hh.1.2⟩)
    change valence G (without U x) z=_ at h₂
    change _≤valence G B z at h₅
    omega
  have hh := mass_le_of h₀
  rw [mass_add (g:=valence G B) (h:=fun _ => 2) (fun _ _ => rfl),mass_const] at hh
  change _ ≤ _ + card (contacts G A x)*2 at hh
  change _ ≤ _ + 2*card (contacts G A x)
  omega


theorem Projected.squares (h : Projected G U A) :
    mass A (fun z => valence G U z*valence G U z) ≤
      card U*(card U-1)+2*mass U (valence G A) := by
  have hh := mass_le_of (A:=U) (fun _ hx => h.row hx)
  rw [cross_weight G U A (valence G U),
    mass_add (g:=fun _ => card U-1) (h:=fun x => 2*valence G A x) (fun _ _ => rfl),
    mass_const,mass_scale] at hh
  exact hh

theorem integral_tangent (r d : Nat) : (2*r+1)*d≤d*d+r*(r+1) := by
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 by rfl]
  by_cases h : d≤r
  · have := Int.mul_nonneg (show 0≤(r:Int)-d by omega) (show 0≤(r:Int)+1-d by omega)
    grind only
  have := Int.mul_nonneg (show 0≤(d:Int)-r by omega) (show 0≤(d:Int)-r-1 by omega)
  grind only

theorem Projected.tangent (h : Projected G U A) (r : Nat) (hr : 1≤r) :
    (2*r-1)*mass U (valence G A)≤card U*(card U-1)+card A*(r*(r+1)) := by
  have hh := mass_le_of (A:=A) (fun z _ => integral_tangent r (valence G U z))
  rw [mass_scale,←cross_total G U A,
    mass_add (g:=fun z => valence G U z*valence G U z) (h:=fun _ => r*(r+1)) (fun _ _ => rfl),
    mass_const] at hh
  rw [show 2*r+1=2*r-1+2 by omega,Nat.add_mul] at hh
  have := h.squares
  omega

end
end OddForest
