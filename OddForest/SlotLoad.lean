import OddForest.Ranked

/-! Counting assigned slots with incidence weights and with end positions counted separately. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H X U V : VSet n} {L D R : WalkList n} {x y z : Fin n} {a b ρ : Nat} {slots blocks : List (WalkList n)} {q : Nat} {f : Fin n → Nat}


def slotLoad (f : Fin n → Nat) (L : WalkList n) := (L.map f).sum
def touchOrPair (U : VSet n) (L : WalkList n) : Prop :=
  2≤L.length ∨ ∃ v∈L,U v

def touches (U : VSet n) (L : WalkList n) :=
  decide (touchOrPair U L)
def loadHits (U : VSet n) (slots : List (WalkList n)) := (slots.filter (touches U)).length
def vertexHits (U : VSet n) (L : WalkList n) := (L.filter (fun u => decide (U u))).length

theorem load_sum (slots : List (WalkList n)) (f : Fin n → Nat) :
    (slots.map (slotLoad f)).sum=slotLoad f slots.flatten := by
  induction slots with
  | nil => rfl
  | cons h t ih =>
    unfold slotLoad at *
    simp [ih]

theorem load_double (L : WalkList n) (f : Fin n → Nat) :
    slotLoad f (doubledList L)=2*slotLoad f L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [show doubledList (x::L)=x::x::doubledList L by rfl]
    unfold slotLoad at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem load_bound {I : VSet slots.length} (f : Fin n → Nat)
    (h : ∀ i, I i → a≤slotLoad f (slots.get i)) :
    card I*a≤slotLoad f slots.flatten := by
  have h₁ := mass_ge (S:=I) (p:=a) (f:=fun i => slotLoad f (slots.get i)) h
  have h₂ := mass_mono (B:=verts (List.finRange slots.length)) (fun i => slotLoad f (slots.get i))
    (fun i _ => List.mem_finRange i : inside I (verts (List.finRange slots.length)))
  rw [←permMass _ (List.nodup_finRange _)] at h₂
  have he := congrArg (fun t => (t.map (slotLoad f)).sum) (map_all slots)
  simp only [List.map_map,Function.comp_def] at he
  rw [he,load_sum] at h₂
  exact Nat.le_trans h₁ h₂

theorem gaps_hit (x : Fin n) (L : WalkList n) (U : VSet n) :
    loadHits U (gaps x L)≤L.length+vertexHits U (x::L) := by
  induction L generalizing x with
  | nil =>
    by_cases h : U x <;> simp [loadHits,vertexHits,touches,touchOrPair,gaps,h]
  | cons y L ih =>
    have h₀ := ih y
    simp only [loadHits,vertexHits] at *
    rw [gaps,List.filter_cons,List.filter_cons,List.length_cons]
    split <;> split <;> try simp only [List.length_cons]
    all_goals  omega

theorem requests_hit (hl : 2≤L.length) (U : VSet n) :
    loadHits U (requests L)+1≤L.length+vertexHits U L := by
  match L with
  | [] => simp at hl
  | [x] => simp at hl
  | x::y::T =>
    have h₀ := gaps_hit y T U
    simp only [loadHits,vertexHits] at *
    rw [requests,gaps,List.filter_cons,List.filter_cons]
    rw [show touches U [x]=decide (U x) by simp [touches,touchOrPair],List.filter_cons (p := fun u => decide (U u))]
    split <;> split <;> try simp only [List.length_cons]
    all_goals  omega

theorem blocks_hit (hh : ∀ L∈blocks,2≤L.length) (U : VSet n) :
    loadHits U (blocks.flatMap requests)+blocks.length≤
      blocks.flatten.length+vertexHits U blocks.flatten := by
  induction blocks with
  | nil => simp [loadHits,vertexHits]
  | cons h t ih =>
    have h₁ := requests_hit (hh h List.mem_cons_self) U
    have h₂ := ih (fun _ hv => hh _ (List.mem_cons_of_mem _ hv))
    simp only [loadHits,vertexHits,List.flatMap_cons,List.flatten_cons,List.filter_append,
      List.length_append,List.length_cons] at *
    omega

def freeSlots (x : Fin n) (L : WalkList n) (blocks : List (WalkList n)) :=
  gaps x L ++ blocks.flatMap requests

theorem slots_hit (hh : ∀ L∈blocks,2≤L.length)
    (hd : ((x::L)++blocks.flatten).Nodup) (U : VSet n) :
    loadHits U (freeSlots x L blocks)+(blocks.length+1)≤
      ((x::L)++blocks.flatten).length+card U := by
  have h₁ := blocks_hit hh U
  have h₂ := gaps_hit x L U
  have h₃ : vertexHits U ((x::L)++blocks.flatten)≤card U :=
    lenSubset (hd.sublist List.filter_sublist) (r:=vertices U)
      (fun _ hm => vertexMem.mpr (of_decide_eq_true (List.mem_filter.mp hm).2))
  simp only [loadHits,vertexHits,freeSlots,List.filter_append,List.length_append,List.length_cons] at *
  omega


theorem free_flat (x : Fin n) (L : WalkList n) (blocks : List (WalkList n)) :
    x::(freeSlots x L blocks).flatten=doubledList ((x::L)++blocks.flatten) := by
  simp only [freeSlots,List.flatten_append,flat_gaps,flat_blocks]
  simp [doubledList]

theorem free_plan {A : VSet n} (hd : ((x::L)++blocks.flatten).Nodup)
    (hi : inside (verts ((x::L)++blocks.flatten)) A) : SlotPlan A (freeSlots x L blocks) := by
  have he := free_flat x L blocks
  refine ⟨?_,?_,?_⟩
  · intro i y hy
    have hz := List.mem_cons_of_mem x (List.mem_flatten.mpr ⟨_,List.get_mem _ i,hy⟩)
    rw [he,in_double] at hz
    exact hi _ hz
  · have hh := blocks_pairwise (blocks:=(x::L)::blocks) (by rwa [List.flatten_cons])
    rw [List.flatMap_cons,requests,List.cons_append,List.pairwise_cons] at hh
    exact hh.2
  intro B I h
  have hh := Nat.le_trans (index_hits (I:=I) (f:=fun L => ∃x∈L,B x)
    (inst:=fun L => Nat.decidableExistsFin (fun x => x∈L ∧ B x)) h)
    (hit_count (freeSlots x L blocks) B)
  have hh' := hits_double ((x::L)++blocks.flatten) B
  rw [←he,List.filter_cons] at hh'
  have hu := lenSubset (hd.sublist (List.filter_sublist (p:=fun x => decide (B x))))
    (r:=vertices B) (fun _ hm => vertexMem.mpr (of_decide_eq_true (List.mem_filter.mp hm).2))
  unfold card vertices at *
  split at hh' <;> try simp only [List.length_cons] at hh'
  all_goals omega

def LocalSlot (D L : WalkList n) : Prop :=
  (∃ v,L=[v]) ∨ ∃ y z,L=[y,z] ∧ D.length≤D.idxOf y+D.idxOf z+1 ∧ y≠z

theorem gaps_local (h : neighboring D (x::L)) (hd : (x::L).Nodup)
    (hr : R∈gaps x L) : LocalSlot D R := by
  induction L generalizing x with
  | nil =>
    simp [gaps] at hr
    exact .inl ⟨x,hr⟩
  | cons y T ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hr with rfl|hr
    · exact .inr ⟨x,y,rfl,h [] x y T rfl,by intro e;exact hn (by simp [e])⟩
    exact ih (h.part (A:=[x]) (B:=[]) (by simp)) ht hr

theorem blocks_local (h : ∀ L∈blocks,neighboring D L ∧ 2≤L.length)
    (hd : blocks.flatten.Nodup) (hr : R∈blocks.flatMap requests) : LocalSlot D R := by
  obtain ⟨L,hm,hr⟩ := List.mem_flatMap.mp hr
  have hh : L.Nodup := hd.sublist (List.sublist_flatten_of_mem hm)
  cases L with
  | nil => have := (h [] hm).2; simp at this
  | cons y T =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact .inl ⟨y,rfl⟩
    exact gaps_local (h _ hm).1 hh hr

end
end OddForest
