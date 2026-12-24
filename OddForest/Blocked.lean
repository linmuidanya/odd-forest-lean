import OddForest.Requests

/-! Incidence obstructions to a system of distinct representatives for the slots. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {A B U X : VSet n} {H L : WalkList n} {blocks slots : List (WalkList n)} {x y : Fin n} {t : Nat}


def fitsAt (G : Graph n) (H : WalkList n) (y : Fin n) :=
  ∀ x∈H, adj G y x

def Assignable (G : Graph n) (X : VSet n) (slots : List (WalkList n)) : Prop :=
  ∃ f : Fin slots.length → Fin n, (∀ i, X (f i) ∧ fitsAt G (slots.get i) (f i)) ∧
    ∀ i j, f i=f j → i=j

def holes (G : Graph n) (A : VSet n) (y : Fin n) : VSet n :=
  fun x => A x ∧ ¬adj G y x

def width (G : Graph n) (A : VSet n) (y : Fin n) := card (holes G A y)

theorem width_sum (G : Graph n) (A : VSet n) (y : Fin n) :
    width G A y+valence G A y=card A := by
  have hi : inside (contacts G A y) A := fun _ h => h.1
  have hd : diff A (contacts G A y)=holes G A y := by
    funext x
    simp [diff,contacts,holes]
    exact fun h => Or.inl h
  have he := card_diff hi
  rw [hd] at he
  exact (Nat.add_comm _ _).trans he.symm

theorem mass_width (G : Graph n) (hd : apart X A) :
    mass X (width G A)=cutMiss G A X := by
  have ha := mass_complement (A:=X) (f:=width G A) (g:=valence G A)
    (fun y _ => width_sum G A y)
  rw [←mass_cut G hd] at ha
  exact Nat.add_right_cancel (ha.trans (cutMiss_eq G hd).symm)

theorem sub_width (G : Graph n) (hd : apart X A) (hu : inside U X) :
    mass U (width G A)≤cutMiss G A X := by
  rw [←mass_width G hd,mass_diff _ hu]
  omega

structure Blocked (G : Graph n) (X : VSet n) (slots : List (WalkList n))
    (I : VSet slots.length) (U : VSet n) : Prop where
  pos : 1≤card I
  part : inside U X
  many : card X+1≤card I+card U
  clash : ∀ i, I i → ∀ y, U y → ¬fitsAt G (slots.get i) y

theorem assignment (h : ∀ I U, ¬Blocked G X slots I U) : Assignable G X slots := by
  let C : Fin slots.length → VSet n := fun i y => X y ∧ fitsAt G (slots.get i) y
  apply hall C
  intro I
  change card I≤card (hallChoices C I)
  apply Nat.le_of_not_gt
  intro hh
  have hi : inside (hallChoices C I) X := by
    rintro y ⟨i,_,hx,_⟩
    exact hx
  apply h I (diff X (hallChoices C I))
  refine ⟨by omega,fun _ hy => hy.1,?_,fun i hI y hy hh => hy.2 ⟨i,hI,hy.1,hh⟩⟩
  have := card_diff hi
  omega

variable {I : VSet slots.length}

theorem Blocked.missing (h : Blocked G X slots I U) (hs : SlotPlan A slots)
    {i : Fin slots.length} (hi : I i) (hy : U y) :
    ∃ x∈slots.get i, holes G A y x := by
  apply Classical.byContradiction
  intro hc
  apply h.clash i hi y hy
  intro x hx
  exact Classical.byContradiction (fun hn => hc ⟨x,hx,hs.inside _ _ hx,hn⟩)

theorem Blocked.weight (h : Blocked G X slots I U) (hs : SlotPlan A slots)
    (hy : U y) : card I ≤ 2*width G A y :=
  hs.hit _ _ (fun _ hi => h.missing hs hi hy)

theorem Blocked.loss (h : Blocked G X slots I U) (hs : SlotPlan A slots)
    (hd : apart X A) : card U≤cutMiss G A X ∧ card U*card I≤2*cutMiss G A X := by
  have h₀ := h.pos
  have h₁ := mass_ge (S:=U) (p:=card I) (f:=fun y => 2*width G A y)
    (fun _ hy => h.weight hs hy)
  rw [mass_scale] at h₁
  have h₂ := mass_ge (S:=U) (p:=1) (f:=width G A) (fun y hy => by
    have := h.weight hs hy; omega)
  rw [Nat.mul_one] at h₂
  have := sub_width G hd h.part
  omega

theorem Blocked.unique (h : Blocked G X slots I U) (hs : SlotPlan A slots)
    (hd : apart X A) (hl : cutMiss G A X≤card U) (hy : U y) (ha : holes G A y x)
    {z : Fin n} (hb : holes G A y z) : x=z := by
  have h₀ := h.pos
  have h₂ := mass_ge (S:=without U y) (p:=1) (f:=width G A) (fun y hy => by
    have := h.weight hs hy.1; omega)
  rw [Nat.mul_one] at h₂
  have hu := sub_width G hd h.part
  rw [mass_remove _ hy] at hu
  have := removeOneCard hy
  have hc : card (holes G A y)≤1 := by change width G A y≤1;omega
  apply Classical.byContradiction
  intro he
  have ht : 1≤card (without (holes G A y) x) :=
    List.length_pos_of_mem (vertexMem.mpr (show without (holes G A y) x z from ⟨hb,Ne.symm he⟩))
  have := removeOneCard ha
  omega


theorem Blocked.common_hole (h : Blocked G X slots I U) (hs : SlotPlan A slots)
    (hd : apart X A) (hl : cutMiss G A X≤card U) (hj : 2≤card I) (hu : 0<card U) :
    ∃ x, A x ∧ card U+valence G X x≤card X := by
  obtain ⟨i,j,hi,hj,hne⟩ := twoIn hj
  obtain ⟨y,hy⟩ := cardPos hu
  obtain ⟨x,hxi,hax⟩ := h.missing hs hi hy
  obtain ⟨x',hxj,hax'⟩ := h.missing hs hj hy
  have he := h.unique hs hd hl hy hax hax'
  subst x'
  have hh : ∀z,U z → ¬adj G x z := by
    intro z hz
    obtain ⟨v,hvi,hav⟩ := h.missing hs hi hz
    obtain ⟨v',hvj,hav'⟩ := h.missing hs hj hz
    have he := h.unique hs hd hl hz hav hav'
    subst v'
    have he' := hs.common hne _ hxi hxj _ hvi hvj
    subst v
    exact fun h' => hav.2 (adjSym h')
  have ha : apart U (contacts G X x) := fun _ hz h' => hh _ hz h'.2
  refine ⟨x,hax.1,?_⟩
  change card U+card (contacts G X x)≤card X
  rw [←card_union ha]
  exact cardMono (fun _ hz => Or.elim hz (h.part _) (fun h' => h'.1))

theorem slot_product {m j u a : Nat} (hm : m+1≤j+u) (hl : a≤j)
    (hr : j+a≤m+1) : (m+1-a)*a ≤ u*j := by
  have h₁ := Nat.mul_le_mul_right j (show m+1-j≤u by omega)
  apply Nat.le_trans _ h₁
  have h₂ : (m+1-j)*j ≥ (m+1-a)*a := by
    have h₃ : ∀ x y z : Nat, (y+z)*(y+x) ≥ (x+y+z)*y := by
      intro x y z
      have h₄ : 0≤x*z := Nat.zero_le _
      grind only
    have h₄ := h₃ (j-a) a (m+1-j-a)
    rw [show a+(m+1-j-a)=m+1-j by omega,show a+(j-a)=j by omega,
      show j-a+a+(m+1-j-a)=m+1-a by omega] at h₄
    exact h₄
  exact h₂

theorem DenseCut.assign (hc : DenseCut G A X slots.length) (hs : SlotPlan A slots)
    (ht : 4≤slots.length) : Assignable G X slots := by
  apply assignment
  intro I U h
  obtain ⟨hu,hj⟩ := h.loss hs hc.disjoint
  have hm := h.many
  have hj' := cardLe I
  have hp := h.pos
  have hl := hc.order
  have hs' := hc.sparse
  by_cases h₀ : card X=slots.length
  · have h₁ := hc.exactSize h₀
    have h₂ := slot_product hm hp (by omega)
    rw [Nat.mul_one] at h₂
    omega
  have hp' : 2≤card I := by omega
  by_cases h₀ : card X≤slots.length+1
  · have h₁ := hc.tight h₀
    have h₂ := slot_product hm hp' (by omega)
    omega
  by_cases h₁ : 3≤card I
  · have h₂ := slot_product hm h₁ (by omega)
    omega
  obtain ⟨x,hx,hval⟩ := h.common_hole hs hc.disjoint (by omega) hp' (by omega)
  have := hc.minimum x hx
  omega

end
end OddForest
