import OddForest.Orbit

/-! Elementary finite-set and incidence sums for the cycle argument. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {A B C : VSet n} {x : Fin n} {i d : Nat} {f g : Fin n → Nat}


def diff (A B : VSet n) : VSet n := fun v => A v ∧ ¬B v
def meet (A B : VSet n) : VSet n := fun v => A v ∧ B v
def imageOf (A : VSet n) (f : Fin n → Fin n) : VSet n := fun y => ∃ x, A x ∧ f x=y
def mass (A : VSet n) (f : Fin n → Nat) := ((vertices A).map f).sum

theorem permVerts (hp : P.Nodup) : P.Perm (vertices (verts P)) := by
  rw [List.perm_ext_iff_of_nodup hp (distinctVertices _)]
  intro x;exact vertexMem.symm

theorem permMass (f : Fin n → Nat) (hp : P.Nodup) :
    (P.map f).sum = mass (verts P) f := ((permVerts hp).map f).sum_nat

theorem unionPerm (h : apart A B) :
    ((vertices A)++(vertices B)).Perm (vertices (unionV A B)) := by
  have hn : ((vertices A)++(vertices B)).Nodup := by
    rw [List.nodup_append]
    exact ⟨distinctVertices _,distinctVertices _,by
      rintro x hx y hy rfl; exact h x (vertexMem.mp hx) (vertexMem.mp hy)⟩
  rw [List.perm_ext_iff_of_nodup hn (distinctVertices _)]
  intro x; simp [vertexMem,unionV]

theorem card_union (h : apart A B) : card (unionV A B)=card A+card B :=
  (unionPerm h).length_eq.symm.trans (List.length_append)

theorem mass_union (f : Fin n → Nat) (h : apart A B) :
    mass (unionV A B) f = mass A f + mass B f := by
  unfold mass
  rw [← ((unionPerm h).map f).sum_nat,List.map_append,List.sum_append]

theorem diff_parts (h : inside B A) : unionV B (diff A B) = A := by
  funext x;unfold diff unionV;specialize h x;grind

theorem card_diff (h : inside B A) : card A=card B+card (diff A B) := by
  rw [←card_union (show apart B (diff A B) from fun _ hb he => he.2 hb),diff_parts h]

theorem mass_diff (f : Fin n → Nat) (h : inside B A) :
    mass A f=mass B f+mass (diff A B) f := by
  rw [←mass_union f (show apart B (diff A B) from fun _ hb he => he.2 hb),diff_parts h]

theorem meet_parts (A B : VSet n) : unionV (meet A B) (diff A B)=A := by
  funext x;unfold unionV meet diff;grind

theorem meet_disjoint (A B : VSet n) : apart (meet A B) (diff A B) := fun _ h h' => h'.2 h.2

theorem card_meet (A B : VSet n) : card A=card (meet A B)+card (diff A B) := by
  rw [←card_union (meet_disjoint A B),meet_parts]

theorem mass_meet (A B : VSet n) (f : Fin n → Nat) :
    mass A f=mass (meet A B) f+mass (diff A B) f := by
  rw [←mass_union f (meet_disjoint A B),meet_parts]

theorem meet_comm (A B : VSet n) : meet A B = meet B A := by
  funext x;unfold meet;exact propext and_comm

theorem card_image {f : Fin n → Fin n} (A : VSet n)
    (hi : ∀ x, A x → ∀ y, A y → f x = f y → x=y) :
    card (imageOf A f) = card A := by
  have hn := mappedDistinct (f:=f) (distinctVertices A) (fun x hx y hy =>
    hi x (vertexMem.mp hx) y (vertexMem.mp hy))
  have hp : ((vertices A).map f).Perm (vertices (imageOf A f)) := by
    rw [List.perm_ext_iff_of_nodup hn (distinctVertices _)]
    intro x; simp [imageOf,vertexMem]
  exact hp.length_eq.symm.trans (List.length_map _)

theorem card_inject {f : Fin n → Fin n} (A B : VSet n)
    (hm : ∀ x, A x → B (f x)) (hi : ∀ x, A x → ∀ y, A y → f x=f y → x=y) :
    card A ≤ card B := by
  have h := cardMono (S:=imageOf A f) (T:=B) (by rintro _ ⟨x,hx,rfl⟩;exact hm x hx)
  rwa [card_image A hi] at h

theorem card_union_le (A B : VSet n) : card (unionV A B) ≤ card A+card B := by
  have he : unionV A B=unionV A (diff B A) := by funext x;unfold unionV diff;grind
  rw [he,card_union (show apart A (diff B A) from fun _ h h' => h'.2 h)]
  exact Nat.add_le_add_left (cardMono (S:=diff B A) (fun _ h => h.1)) _

theorem mass_remove (f : Fin n → Nat) (hx : A x) :
    mass A f = f x + mass (without A x) f := by
  have hd : (x::vertices (without A x)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (vertexMem.mp h).2 rfl,distinctVertices _⟩
  have hp : (x::vertices (without A x)).Perm (vertices A) := by
    rw [List.perm_ext_iff_of_nodup hd (distinctVertices _)]
    intro y; simp [vertexMem,without];grind
  exact ((hp.map f).sum_nat).symm

theorem mass_le {A : VSet n} (h : ∀ x, A x → f x ≤ d) :
    mass A f ≤ card A*d := by
  by_cases hc : 0 < card A
  · obtain ⟨x,hx⟩ := cardPos hc
    have ht := mass_le (A:=without A x) (fun y hy => h y hy.1)
    rw [mass_remove f hx,←removeOneCard hx,Nat.succ_mul]
    have := h x hx;omega
  have he : vertices A=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hc)
  simp [mass,he]
termination_by card A
decreasing_by have := removeOneCard hx;omega

theorem mass_pair (h : ∀ x, A x → ∀ y, A y → x≠y → f x + f y ≤ d)
    (ha : 2 ≤ card A) : 2*mass A f ≤ card A*d := by
  by_cases hu : ∃ x, A x ∧ d < 2*f x
  · obtain ⟨x,hx,hx'⟩ := hu
    have hc := removeOneCard hx
    obtain ⟨y,hy,hne⟩ := cardPos (show 0<card (without A x) by omega)
    have hg := h x hx y hy hne.symm
    have hsum := mass_le (A:=without A x) (f:=f) (d:=d-f x)
      (fun z hz => Nat.le_sub_of_add_le (h z hz.1 x hx hz.2))
    have h₁ := Nat.sub_add_cancel (show f x ≤ d by omega)
    have h₂ := Nat.sub_add_cancel ha
    have he : 2*(f x+card (without A x)*(d-f x)) + (card A-2)*(2*f x-d) =
        card A*d := by
      have := Nat.sub_add_cancel (show d≤2*f x by omega)
      grind
    rw [mass_remove f hx]
    omega
  have h1 := mass_le (A:=A) (f:=f) (d:=d/2)
    (fun x hx => by have := Nat.le_of_not_gt (fun h => hu ⟨x,hx,h⟩);omega)
  have := Nat.mul_le_mul_left (card A) (show 2*(d/2) ≤ d by omega)
  rw [show card A*(2*(d/2))=2*(card A*(d/2)) by grind] at this
  omega

theorem mass_le_of {A : VSet n} (h : ∀ x, A x → f x≤g x) : mass A f ≤ mass A g := by
  by_cases hc : 0<card A
  · obtain ⟨x,hx⟩ := cardPos hc
    have ht := mass_le_of (A:=without A x) (fun y hy => h y hy.1)
    rw [mass_remove f hx,mass_remove g hx];exact Nat.add_le_add (h x hx) ht
  have he : vertices A=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hc)
  simp [mass,he]
termination_by card A
decreasing_by have := removeOneCard hx;omega

theorem mass_eq {A : VSet n} (h : ∀ x, A x → f x=g x) : mass A f = mass A g :=
  Nat.le_antisymm (mass_le_of (fun x hx => Nat.le_of_eq (h x hx)))
    (mass_le_of (fun x hx => Nat.le_of_eq (h x hx).symm))

theorem mass_complement {A : VSet n} (h : ∀ x, A x → f x+g x=d) :
    mass A f+mass A g=card A*d := by
  by_cases hc : 0<card A
  · obtain ⟨x,hx⟩ := cardPos hc
    have ht := mass_complement (A:=without A x) (fun y hy => h y hy.1)
    rw [mass_remove f hx,mass_remove g hx,←removeOneCard hx,Nat.succ_mul]
    have := h x hx;omega
  have he : vertices A=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hc)
  simp [mass,he,show card A=0 by omega]
termination_by card A
decreasing_by have := removeOneCard hx;omega

end
end OddForest
