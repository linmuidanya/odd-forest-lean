import OddForest.SlotLoad

/-! Properties of the reduced slot list after prefacing a path by a triple. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H X U V : VSet n} {L D R : WalkList n} {x y z : Fin n} {a b ρ : Nat} {slots blocks : List (WalkList n)} {q : Nat} {f : Fin n → Nat}


structure Positions (H : VSet n) (D : WalkList n) (q : Nat)
    (slots : List (WalkList n)) : Prop where
  basic : SlotPlan H slots
  number : slots.length+1=card H+q
  form : ∀ i, LocalSlot D (slots.get i)
  count : ∀ U I, (∀ i,I i → touchOrPair U (slots.get i)) → card I+q≤card H+card U
  total : ∀ f, slotLoad f slots.flatten≤2*mass H f

theorem free_positions (h : neighboring D (x::L))
    (hh : ∀ R∈blocks,neighboring D R ∧ 2≤R.length)
    (hd : ((x::L)++blocks.flatten).Nodup) (hi : verts ((x::L)++blocks.flatten)=H)
    (hl : blocks.length+1=q) : Positions H D q (freeSlots x L blocks) := by
  have hc := cardList hd
  rw [hi] at hc
  refine ⟨free_plan hd (by rw [hi];exact fun _ h => h),?_,?_,?_,?_⟩
  · simp only [freeSlots,List.length_append,gaps_length,count_blocks]
    simp only [List.length_append,List.length_cons] at hc
    omega
  · intro i
    have hm := List.get_mem (freeSlots x L blocks) i
    obtain ⟨h₁,h₂,_⟩ := List.nodup_append.mp hd
    rcases List.mem_append.mp hm with hv|hv
    · exact gaps_local h h₁ hv
    exact blocks_local hh h₂ hv
  · intro U I hi
    have h₀ : card I≤loadHits U (freeSlots x L blocks) :=
      index_hits (I:=I) (f:=touchOrPair U) hi
    have ht := slots_hit (fun _ h => (hh _ h).2) hd U
    omega
  intro f
  have ht := load_double ((x::L)++blocks.flatten) f
  rw [←free_flat] at ht
  unfold slotLoad at *
  rw [List.map_cons,List.sum_cons,permMass _ hd,hi] at ht
  omega

theorem Positions.budget {I : VSet slots.length} (hp : Positions H D q slots)
    (f : Fin n → Nat) (h : ∀ i,I i → a≤slotLoad f (slots.get i)) :
    card I*a≤2*mass H f :=
  Nat.le_trans (load_bound f h) (hp.total f)

def tag (U : VSet n) (v : Fin n) : Nat := if U v then 1 else 0

theorem mass_tag (H U : VSet n) : mass H (tag U)≤card U := by
  have h₁ := mass_le (A:=meet H U) (f:=tag U) (d:=1) (fun x _ => by unfold tag; split <;> omega)
  have h₂ := mass_le (A:=diff H U) (f:=tag U) (d:=0) (fun x hx => by simp [tag,hx.2])
  have h₃ := cardMono (fun _ hx => hx.2 : inside (meet H U) U)
  rw [mass_meet H U]
  omega

theorem Positions.band {I : VSet slots.length} (hp : Positions H D q slots)
    (h : ∀ i,I i → ∃ x y, slots.get i=[x,y] ∧ U x ∧ U y) :
    card I≤card U := by
  have hb := hp.budget (I:=I) (a:=2) (tag U) (by
    intro i hi
    obtain ⟨x,y,he,hx,hy⟩ := h i hi
    rw [he];simp [slotLoad,tag,hx,hy])
  have := mass_tag H U
  omega

theorem Positions.inner {I : VSet slots.length} (hp : Positions H D q slots)
    (h : ∀ i,I i → 2≤(slots.get i).length) :
    card I+q≤card H := by
  have h₀ := hp.count (fun _ => False) I (fun i hi => Or.inl (h i hi))
  have he : card (n:=n) (fun _ => False)=0 := by simp [card]
  omega

theorem Positions.more {I : VSet slots.length} (hp : Positions H D q slots)
    (hb : Blocked G U slots I V) (hy : V y) : card I+q≤card H+width G H y :=
  hp.count (holes G H y) I (fun _ hi => Or.inr (hb.missing hp.basic hi hy))

end
end OddForest
