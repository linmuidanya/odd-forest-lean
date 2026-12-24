import OddForest.Starts

/-! Restoring a full path from a starting triple and completing all other paths as separate components. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H X U V : VSet n} {L D R : WalkList n} {x y z : Fin n} {a b ρ : Nat} {slots blocks : List (WalkList n)} {q : Nat} {f : Fin n → Nat} {u v w : Fin n}


theorem filled_copy (ha : Assignable G U (freeSlots x L blocks))
    (hd : ((x::L)++blocks.flatten).Nodup)
    (hs : apart U (verts ((x::L)++blocks.flatten)))
    (ht : apart (verts [u,v,z]) (unionV U (verts ((x::L)++blocks.flatten))))
    (e₁ : adj G u v) (e₂ : adj G v z) (e₃ : adj G z x) (hne : u≠z) :
    copyIn G ((2*(x::L).length+3)::pathSizes blocks) := by
  obtain ⟨rows,hr,hi,h⟩ := ha.seated
  unfold freeSlots at h
  obtain ⟨Y,W,rfl,hY,hW⟩ := h.split
  obtain ⟨h₁,h₂,h₃⟩ := List.nodup_append.mp hd
  obtain ⟨h₄,h₅,h₆⟩ := List.nodup_append.mp hr
  have h₀ (w : Fin n) (hw : w∈Y ∨ w∈W) (hh : w∈x::L ∨ w∈blocks.flatten) : False :=
    hs w (hi w (List.mem_append.mpr hw)) (List.mem_append.mpr hh)
  obtain ⟨P,hp,hx,hl,hp'⟩ := hY.tailPath h₁ h₄
    (fun w hw hh => h₀ w (.inl hw) (.inl hh))
  obtain ⟨ps,⟨hF,hp₁⟩,hp₂,hz⟩ := hW.pack h₂ h₅
    (fun w hw hh => h₀ w (.inr hw) (.inr hh))
  have hfree : ∀ w∈[u,v,z], w∉P ∧ w∉ps.flatten := by
    intro w hw
    constructor
    · intro hh
      apply ht w hw
      rcases hp' w hh with hm|hm
      · exact Or.inr (List.mem_append.mpr (.inl hm))
      exact Or.inl (hi _ (List.mem_append.mpr (.inl hm)))
    intro hh
    apply ht w hw
    rcases hz w hh with hm|hm
    · exact Or.inr (List.mem_append.mpr (.inr hm))
    exact Or.inl (hi _ (List.mem_append.mpr (.inr hm)))
  have hz₁ := pathPrepend hp hx e₃ trivial (hfree z (by simp)).1
  have hv₁ := pathPrepend hz₁ rfl e₂ trivial
    (by simp [adjNe e₂,(hfree v (by simp)).1])
  have hu₁ := pathPrepend hv₁ rfl e₁ trivial
    (by simp [adjNe e₁,hne,(hfree u (by simp)).1])
  refine ⟨(u::v::z::P)::ps,⟨?_,?_⟩,?_⟩
  · simp only [List.map_cons,hF,List.length_cons,hl]
  · rw [List.flatten_cons,List.nodup_append]
    refine ⟨hu₁.2.1,hp₁,?_⟩
    rintro w hw y hy rfl
    have hno : w∉[u,v,z] := fun h' => (hfree _ h').2 hy
    have hm : w∈P := by simp at hw hno;grind
    rcases hp' _ hm with hA|hA <;> rcases hz _ hy with hB|hB
    · exact h₃ _ hA _ hB rfl
    · exact h₀ _ (.inr hB) (.inl hA)
    · exact h₀ _ (.inl hA) (.inr hB)
    exact h₆ _ hA _ hB rfl
  intro e he
  change e∈((u::v::z::P)::ps).flatMap pathEdges at he
  rw [List.flatMap_cons,List.mem_append] at he
  exact he.elim (hu₁.2.2.2 e) (hp₂ e)

theorem assembled (ha : Assignable G U (freeSlots x L blocks))
    (hr : rainbow c G) (hh : ((x::L)++blocks.flatten).Nodup)
    (he : verts ((x::L)++blocks.flatten)=H)
    (hs : apart H U) (ht : apart (verts [u,v,z]) (unionV U H))
    (e₁ : adj G u v) (e₂ : adj G v z) (e₃ : adj G z x) (hne : u≠z) :
    HasRainbowCopy c ((2*(x::L).length+3)::pathSizes blocks) := by
  rw [←he] at hs ht
  obtain ⟨ps,hc,hg⟩ := filled_copy ha hh (fun v hv hw => hs v hw hv) ht e₁ e₂ e₃ hne
  obtain ⟨G',hr',hg'⟩ := extendRainbow hr
  exact repCopy hr' ⟨ps,hc,fun e hm => hg' e (hg e hm)⟩


theorem Assignable.expand (ha : Assignable G U slots) (hi : inside U V) :
    Assignable G V slots := by
  obtain ⟨f,hh,hn⟩ := ha
  exact ⟨f,fun i => ⟨hi _ (hh i).1,(hh i).2⟩,hn⟩

theorem Recruits.finish {Z : Nat} {t r β ψ C : Int} {G' : Graph n}
    (h : Recruits G H X S q Z t r β ψ C)
    (hD : Ranked G H X D) (hh : ((x::L)++blocks.flatten).Nodup)
    (he : verts ((x::L)++blocks.flatten)=H)
    (hp : Positions H D q (freeSlots x L blocks))
    (hr : rainbow c G') (hz : tips G' X z) (hx : adj G' z x)
    (hc : G'=G ∨ cutMiss G' H X<Z) :
    HasRainbowCopy c ((2*(x::L).length+3)::pathSizes blocks) := by
  obtain ⟨hz,u,v,hu,hv,e₁,e₂,hne⟩ := hz
  let W := verts [u,v,z]
  let A := diff X W
  have hW : inside W X := by
    intro w hw
    change w∈[u,v,z] at hw
    simp at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have hw : card W=3 := cardList (p:=[u,v,z]) (by simp [adjNe e₁,hne,adjNe e₂])
  have hA : inside A X := fun _ hv => hv.1
  have hsize : card A+3=card X := by
    have := card_diff hW
    unfold A;omega
  have hd : apart H (unionV A S) := fun w hh hw =>
    hw.elim (fun hy => h.apartHX w hh (hA w hy)) (fun hy => h.split w hy (.inl hh))
  have ht : apart W (unionV (unionV A S) H) := by
    rintro w hw ((ha|hs)|hh)
    · exact ha.2 hw
    · exact h.split w hs (.inr (hW w hw))
    exact h.apartHX w hh (hW w hw)
  apply assembled _ hr hh he hd ht e₁ e₂ hx hne
  rcases hc with rfl|hc
  · exact h.assign hp hD hA hsize
  have h₁ := h.coverOrder
  have h₂ := h.order
  have h₃ := h.room
  have h₄ := hp.number
  exact (tight_slots h.apartHX hA hp.basic (by omega) (by omega)).expand (fun _ => Or.inl)


theorem Recruits.fill {Z : Nat} {t r β ψ C : Int}
    (h : Recruits G H X S (F.length+1) Z t r β ψ C) (hr : rainbow c G)
    (ha : 1≤a) (ho : OddOrders F) (hs : ∀ k∈F,5≤k)
    (hl : 2*card H+F.length=2*a+F.sum) :
    HasRainbowCopy c ((2*a+3)::F) := by
  obtain ⟨D,hD⟩ := rankHubs G H X
  have h₁ := alternate_simple hD.simple
  have h₂ := alternate_near hD.simple
  have h₃ := alternate_length D
  have hd := hD.length
  obtain ⟨U,hU,hu⟩ := allStarts h₂ h₁ ha ho hs (by omega)
  have hi : inside U H := by
    rw [←hD.labels]
    exact fun v hv => alternate_in D v (possible_in (hu v hv))
  obtain ⟨G',v,z,hr',hv,hz,hx,hc⟩ :=
    h.toBank.toReady.start hr hi (by have := h.coverOrder;omega)
  obtain ⟨L,blocks,hp,ha',hF,hL,hB⟩ := hu v hv
  have hh := hp.nodup_iff.mpr h₁
  have h₄ : inside (verts ((v::L)++blocks.flatten)) H := by
    rw [←hD.labels]
    exact fun w hw => alternate_in D w (hp.mem_iff.mp hw)
  have he : verts ((v::L)++blocks.flatten)=H := by
    have hc' := cardList hh
    rw [hp.length_eq,h₃,hd] at hc'
    have hm := card_diff h₄
    funext w
    apply propext
    refine ⟨h₄ _,fun hw => Classical.byContradiction (fun hn => ?_)⟩
    have := removeOneCard (show diff H (verts ((v::L)++blocks.flatten)) w from ⟨hw,hn⟩)
    omega
  have hl' := congrArg List.length hF
  simp only [pathSizes,List.length_map] at hl'
  have hpos := free_positions hL hB hh he (q:=F.length+1) (by omega)
  have ht := h.finish hD hh he hpos hr' hz hx hc
  rw [ha',hF] at ht
  exact ht

theorem Frame.impossible {l t : Nat} (h : Frame F c G P x l t) : False := by
  obtain ⟨K,hK,hb⟩ := h.select
  have hf := h.hard.odd
  have hlong := h.hard.long
  have hh := hf.order
  have hq := hf.1
  have hk := (long_lower hf hlong).1
  have ho := hf.2
  have hr := h.recruits hK hb
  apply h.avoids
  cases F with
  | nil => simp at hq
  | cons k F =>
    have h₁ := ho k List.mem_cons_self
    have h₂ := hk k List.mem_cons_self
    let a := k/2-1
    have he : k=2*a+3 := by unfold a;omega
    have h₃ : OddOrders F := fun _ hm => ho _ (List.mem_cons_of_mem _ hm)
    have h₄ : ∀ i∈F,5≤i := fun _ hm => hk _ (List.mem_cons_of_mem _ hm)
    rw [List.sum_cons,List.length_cons] at hh
    rw [List.length_cons] at hr
    have height : 2*card (diff (reserveSide G P x) K)+F.length=2*a+F.sum := by omega
    have hv := hr.fill h.opt.repr.1 (by omega : 1≤a) h₃ h₄ height
    rwa [←he] at hv

end
end OddForest
