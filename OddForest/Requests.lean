import OddForest.Wide

/-! A path with fixed hub order needs one free vertex at each end and in every internal gap. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {A B U X : VSet n} {H L : WalkList n} {blocks slots : List (WalkList n)} {x y : Fin n}


def gaps (u : Fin n) : WalkList n → List (WalkList n)
  | [] => [[u]]
  | v::V => [u,v]::gaps v V

def requests : WalkList n → List (WalkList n)
  | [] => [[]]
  | u::U => [u]::gaps u U

def doubledList (L : WalkList n) := L.flatMap (fun u => [u,u])

theorem gaps_length (u : Fin n) (L : WalkList n) : (gaps u L).length=L.length+1 := by
  induction L generalizing u with
  | nil => rfl
  | cons v V ih => simp [gaps,ih]

theorem requests_length (L : WalkList n) : (requests L).length=L.length+1 := by
  cases L <;> simp [requests,gaps_length]

theorem flat_gaps (u : Fin n) (L : WalkList n) : (gaps u L).flatten=u::doubledList L := by
  induction L generalizing u with
  | nil => rfl
  | cons v V ih =>
    rw [gaps,List.flatten_cons,ih]
    simp [doubledList]

theorem flat_requests (L : WalkList n) : (requests L).flatten=doubledList L := by
  cases L with
  | nil => rfl
  | cons v V =>
    rw [requests,List.flatten_cons,flat_gaps]
    simp [doubledList]

theorem flat_blocks (blocks : List (WalkList n)) :
    (blocks.flatMap requests).flatten=doubledList blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons,List.flatten_append,flat_requests,ih]
    simp [doubledList]

theorem count_blocks (blocks : List (WalkList n)) :
    (blocks.flatMap requests).length=blocks.flatten.length+blocks.length := by
  induction blocks with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons,List.length_append,requests_length,ih,List.flatten_cons,
      List.length_append,List.length_cons]
    omega

theorem in_double (L : WalkList n) (x : Fin n) : x∈doubledList L ↔ x∈L := by
  simp [doubledList]

def compatible (H L : WalkList n) : Prop :=
  ∀ u, u∈H → u∈L → ∀ v, v∈H → v∈L → u=v

theorem gaps_pairwise (hd : (x::L).Nodup) : (gaps x L).Pairwise compatible := by
  induction L generalizing x with
  | nil => simp [gaps]
  | cons y T ih =>
    obtain ⟨hx,h'⟩ := List.nodup_cons.mp hd
    rw [gaps,List.pairwise_cons]
    refine ⟨?_,ih h'⟩
    intro H hh u hu hu' v hv hv'
    have hxi : x∉H := by
      intro hm
      have := List.mem_flatten.mpr ⟨H,hh,hm⟩
      rw [flat_gaps,List.mem_cons,in_double,←List.mem_cons] at this
      exact hx this
    simp at hu hv
    grind

theorem requests_pairwise (hd : L.Nodup) : (requests L).Pairwise compatible := by
  cases L with
  | nil => simp [requests]
  | cons y T =>
    rw [requests,List.pairwise_cons]
    exact ⟨by intro H hh u hu hu' v hv hv';simp at hu hv;exact hu.trans hv.symm,gaps_pairwise hd⟩

theorem blocks_pairwise (hd : blocks.flatten.Nodup) :
    (blocks.flatMap requests).Pairwise compatible := by
  induction blocks with
  | nil => simp
  | cons h t ih =>
    rw [List.flatten_cons,List.nodup_append] at hd
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨requests_pairwise hd.1,ih hd.2.1,?_⟩
    intro H hh L hl u hu hu'
    have h₁ := List.mem_flatten.mpr ⟨H,hh,hu⟩
    have h₂ := List.mem_flatten.mpr ⟨L,hl,hu'⟩
    rw [flat_requests,in_double] at h₁
    rw [flat_blocks,in_double] at h₂
    exact False.elim (hd.2.2 _ h₁ _ h₂ rfl)

theorem hits_double (L : WalkList n) (B : VSet n) :
    ((doubledList L).filter (fun u => decide (B u))).length =
      2*(L.filter (fun u => decide (B u))).length := by
  induction L with
  | nil => rfl
  | cons u U ih =>
    rw [show doubledList (u::U)=u::u::doubledList U by rfl]
    by_cases h : B u <;> simp [h,ih] <;> omega

theorem hit_count (slots : List (WalkList n)) (B : VSet n) :
    (slots.filter (fun L => decide (∃ x, x∈L ∧ B x))).length ≤
      (slots.flatten.filter (fun x => decide (B x))).length := by
  induction slots with
  | nil => exact Nat.le_refl _
  | cons L T ih =>
    rw [List.flatten_cons,List.filter_append,List.length_append]
    by_cases h : ∃ x, x∈L ∧ B x
    · have hh := h
      obtain ⟨x,hx,hb⟩ := hh
      have h₁ := List.length_pos_of_mem (show x∈L.filter (fun y => decide (B y)) from
        List.mem_filter.mpr ⟨hx,decide_eq_true hb⟩)
      simp only [List.filter_cons,decide_eq_true h,ite_true,List.length_cons]
      omega
    simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false]
    omega

theorem map_all {α : Type} (L : List α) : (List.finRange L.length).map L.get=L := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp

theorem index_hits {α : Type} {L : List α} {I : VSet L.length} {f : α → Prop} [inst : DecidablePred f]
    (h : ∀ i, I i → f (L.get i)) :
    card I≤(L.filter (fun x => decide (f x))).length := by
  have hl := congrArg (fun U => (U.filter (fun x => decide (f x))).length) (map_all L)
  simp only [List.filter_map,List.length_map] at hl
  rw [←hl]
  exact lenSubset (distinctVertices _) (fun i hi => List.mem_filter.mpr
    ⟨List.mem_finRange _,decide_eq_true (h _ (vertexMem.mp hi))⟩)


structure SlotPlan (A : VSet n) (slots : List (WalkList n)) : Prop where
  inside : ∀ (i : Fin slots.length), ∀ x∈slots.get i, A x
  pairs : slots.Pairwise compatible
  hit : ∀ (B : VSet n) (I : VSet slots.length),
    (∀ i, I i → ∃ x∈slots.get i, B x) → card I ≤ 2*card B

theorem slot_plan (hd : blocks.flatten.Nodup) (hi : inside (verts blocks.flatten) A) :
    SlotPlan A (blocks.flatMap requests) := by
  refine ⟨?_,blocks_pairwise hd,?_⟩
  · intro i x hx
    have h := List.mem_flatten.mpr ⟨_,List.get_mem _ i,hx⟩
    rw [flat_blocks,in_double] at h
    exact hi x h
  intro B I h
  have hh := Nat.le_trans (index_hits (I:=I) (f:=fun L => ∃x∈L,B x) (inst:=fun L => Nat.decidableExistsFin (fun x => x∈L ∧ B x)) h)
    (hit_count (blocks.flatMap requests) B)
  rw [flat_blocks,hits_double] at hh
  exact Nat.le_trans hh (Nat.mul_le_mul_left 2 (lenSubset (hd.sublist List.filter_sublist)
    (r:=vertices B) (fun _ hm => vertexMem.mpr (of_decide_eq_true (List.mem_filter.mp hm).2))))

theorem SlotPlan.common (hs : SlotPlan A slots) {i j : Fin slots.length} (h : i ≠ j) :
    compatible (slots.get i) (slots.get j) := by
  rw [List.get_eq_getElem,List.get_eq_getElem]
  by_cases h' : i.val < j.val
  · exact (List.pairwise_iff_getElem.mp hs.pairs) _ _ i.isLt j.isLt h'
  have h'' : j.val < i.val := by omega
  have h₀ := (List.pairwise_iff_getElem.mp hs.pairs) _ _ j.isLt i.isLt h''
  exact fun _ h₁ h₂ _ h₃ h₄ => h₀ _ h₂ h₁ _ h₄ h₃

end
end OddForest
