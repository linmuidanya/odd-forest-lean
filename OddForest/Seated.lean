import OddForest.Blocked

/-! Turning simultaneous assignments into paths on the original graph. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {A B U X : VSet n} {H L : WalkList n} {blocks slots : List (WalkList n)} {x y : Fin n} {t : Nat}


inductive Seated (G : Graph n) : List (WalkList n) → WalkList n → Prop
  | nil : Seated G [] []
  | cons {H : WalkList n} {slots rows y} :
      fitsAt G H y → Seated G slots rows → Seated G (H::slots) (y::rows)

theorem seated_of_fit (f : Fin slots.length → Fin n)
    (h : ∀ i, fitsAt G (slots.get i) (f i)) :
    Seated G slots ((List.finRange slots.length).map f) := by
  induction slots with
  | nil => simp [List.finRange_zero,Seated.nil]
  | cons H T ih =>
    change Seated G (H::T) ((List.finRange (T.length+1)).map f)
    rw [List.finRange_succ,List.map_cons,List.map_map]
    apply Seated.cons (h 0)
    apply ih
    intro i
    exact h i.succ

theorem Assignable.seated (h : Assignable G X slots) :
    ∃ rows, rows.Nodup ∧ inside (verts rows) X ∧ Seated G slots rows := by
  obtain ⟨f,hf,hi⟩ := h
  refine ⟨_,mappedDistinct (List.nodup_finRange _) (f:=f) (fun i _ j _ => hi i j),?_,
    seated_of_fit _ (fun i => (hf i).2)⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact (hf i).1

theorem Seated.split (h : Seated G (slots++blocks) L) :
    ∃ R T, L=R++T ∧ Seated G slots R ∧ Seated G blocks T := by
  induction slots generalizing L with
  | nil => exact ⟨[],L,rfl,.nil,h⟩
  | cons H P ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ rows y hy h =>
      obtain ⟨R,T,rfl,hR,hT⟩ := ih h
      exact ⟨y::R,T,rfl,.cons hy hR,hT⟩

theorem Seated.tailPath (h : Seated G (gaps x H) L) (hh : (x::H).Nodup)
    (hl : L.Nodup) (ha : apart (verts L) (verts (x::H))) :
    ∃ P, pathOn G (allV n) P ∧ P.head?=some x ∧ P.length=2*(H.length+1) ∧
      ∀ z∈P, z∈x::H ∨ z∈L := by
  induction H generalizing x L with
  | nil =>
    rw [gaps] at h
    cases h with
    | @cons _ _ rows y hy h =>
      cases h
      have hx : adj G x y := adjSym (hy x (by simp))
      refine ⟨[x,y],pathPrepend (pathSingleton _ (S:=allV n) (x:=y) trivial) rfl hx trivial ?_,
        rfl,rfl,?_⟩
      · exact fun he => ha x he (by show x∈[x]; simp)
      · simp
  | cons v T ih =>
    rw [gaps] at h
    cases h with
    | @cons _ _ rows y hy h =>
      obtain ⟨hx,hh⟩ := List.nodup_cons.mp hh
      obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
      obtain ⟨P,hp,hv,hp',hi⟩ := ih h hh hl (by
        intro z hz hz'
        exact ha z (List.mem_cons_of_mem y hz) (List.mem_cons_of_mem x hz'))
      have h₁ : y∉P := by
        intro he
        rcases hi y he with hm|hm
        · exact ha y List.mem_cons_self (List.mem_cons_of_mem _ hm)
        exact hn hm
      have h₂ : x∉y::P := by
        intro he
        rcases List.mem_cons.mp he with rfl|he
        · exact ha x List.mem_cons_self List.mem_cons_self
        rcases hi x he with hm|hm
        · exact hx hm
        exact ha x (List.mem_cons_of_mem _ hm) List.mem_cons_self
      have ht := pathPrepend hp hv (hy v (by simp)) trivial h₁
      refine ⟨x::y::P,pathPrepend ht rfl (adjSym (hy x (by simp))) trivial h₂,rfl,?_,?_⟩
      · simp only [List.length_cons]; omega
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Or.inl List.mem_cons_self
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Or.inr List.mem_cons_self
      exact (hi z hz).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem Seated.path (h : Seated G (requests H) L) (hh : H.Nodup)
    (hl : L.Nodup) (ha : apart (verts L) (verts H)) :
    ∃ P, pathOn G (allV n) P ∧ P.length=2*H.length+1 ∧ ∀ z∈P, z∈H ∨ z∈L := by
  cases H with
  | nil =>
    rw [requests] at h
    cases h with
    | @cons _ _ rows y _ h =>
      cases h
      exact ⟨[y],pathSingleton _ trivial,rfl,fun _ hz => Or.inr hz⟩
  | cons x T =>
    rw [requests] at h
    cases h with
    | @cons _ _ rows y hy h =>
      obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
      obtain ⟨P,hp,hv,hp',hi⟩ := h.tailPath hh hl
        (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      have h₁ : y∉P := by
        intro he
        exact (hi y he).elim (ha y List.mem_cons_self) hn
      refine ⟨y::P,pathPrepend hp hv (hy x (by simp)) trivial h₁,?_,?_⟩
      · simp [hp']
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Or.inr List.mem_cons_self
      exact (hi z hz).imp_right (List.mem_cons_of_mem _)


def pathSizes (blocks : List (WalkList n)) := blocks.map (fun H => 2*H.length+1)

theorem Seated.pack (h : Seated G (blocks.flatMap requests) L)
    (hh : blocks.flatten.Nodup) (hl : L.Nodup) (ha : apart (verts L) (verts blocks.flatten)) :
    ∃ ps, IsCopy (pathSizes blocks) ps ∧ subgraph (onEdges (ps.flatMap pathEdges)) G ∧
      ∀ z∈ps.flatten, z∈blocks.flatten ∨ z∈L := by
  induction blocks generalizing L with
  | nil =>
    refine ⟨[],⟨rfl,by simp⟩,?_,?_⟩
    · simp [subgraph,onEdges]
    simp
  | cons H V ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨R,T,rfl,hR,hT⟩ := h.split
    rw [List.flatten_cons] at hh ha
    obtain ⟨hh,hv,h₁⟩ := List.nodup_append.mp hh
    obtain ⟨hr,ht,h₂⟩ := List.nodup_append.mp hl
    have ha₀ : ∀ z, (z∈R ∨ z∈T) → ¬(z∈H ∨ z∈V.flatten) := by
      intro z hz hz'
      exact ha z (List.mem_append.mpr hz) (List.mem_append.mpr hz')
    obtain ⟨P,hp,hp',hi⟩ := hR.path hh hr
      (fun z hz hz' => ha₀ z (Or.inl hz) (Or.inl hz'))
    obtain ⟨ps,⟨hp₁,hp₂⟩,hs,hZ⟩ := ih hT hv ht
      (fun z hz hz' => ha₀ z (Or.inr hz) (Or.inr hz'))
    refine ⟨P::ps,⟨?_,?_⟩,?_,?_⟩
    · rw [List.map_cons,hp₁,hp']; rfl
    · rw [List.flatten_cons,List.nodup_append]
      refine ⟨hp.2.1,hp₂,?_⟩
      rintro x hx y hy rfl
      rcases hi x hx with hx|hx <;> rcases hZ x hy with hy|hy
      · exact h₁ _ hx _ hy rfl
      · exact ha₀ x (Or.inr hy) (Or.inl hx)
      · exact ha₀ x (Or.inl hx) (Or.inr hy)
      exact h₂ _ hx _ hy rfl
    · intro e he
      change e∈(P::ps).flatMap pathEdges at he
      rw [List.flatMap_cons,List.mem_append] at he
      exact he.elim (hp.2.2.2 e) (hs e)
    intro z hz
    simp only [List.flatten_cons,List.mem_append] at hz ⊢
    rcases hz with hz|hz
    · exact (hi z hz).imp Or.inl Or.inl
    exact (hZ z hz).imp Or.inr Or.inr

theorem divide_hubs (ho : OddOrders F) (he : 2*L.length+F.length=F.sum) :
    ∃ blocks, blocks.flatten=L ∧ pathSizes blocks=F := by
  induction F generalizing L with
  | nil =>
    have hz : L=[] := List.eq_nil_of_length_eq_zero (by simp at he; omega)
    exact ⟨[],hz.symm,rfl⟩
  | cons a F ih =>
    have ha := ho a List.mem_cons_self
    have ht : OddOrders F := fun _ hm => ho _ (List.mem_cons_of_mem a hm)
    have hr := ht.order
    simp only [List.sum_cons,List.length_cons] at he
    have hl : a/2≤L.length := by omega
    obtain ⟨t,ht₁,ht₂⟩ := ih (L:=L.drop (a/2)) ht (by rw [List.length_drop]; omega)
    refine ⟨(L.take (a/2))::t,?_,?_⟩
    · rw [List.flatten_cons,ht₁,List.take_append_drop]
    change (2*(L.take (a/2)).length+1)::pathSizes t=a::F
    rw [ht₂,List.length_take,Nat.min_eq_left hl]
    congr 1
    omega

theorem DenseCut.alternating (hf : IsOddLinearForest F)
    (ha : card A=hubs F+1) (hc : DenseCut G A X (hubs F+1+F.length)) :
    copyIn G F := by
  obtain ⟨blocks,hB,hF⟩ := divide_hubs (L:=vertices A) hf.2 (by
    change 2*card A+F.length=F.sum
    have := hf.order; omega)
  have hN : blocks.flatten.Nodup := by rw [hB]; exact distinctVertices _
  have hi : inside (verts blocks.flatten) A := by rw [hB]; exact fun _ h => vertexMem.mp h
  have hl := congrArg List.length hF
  simp only [pathSizes,List.length_map] at hl
  have ht : (blocks.flatMap requests).length=hubs F+1+F.length := by
    rw [count_blocks,hB,hl,←ha]
    rfl
  rw [←ht] at hc
  have hb := hf.minHubs
  have hq := hf.1
  obtain ⟨R,hR,hiR,hs⟩ := (hc.assign (slot_plan hN hi) (by omega)).seated
  obtain ⟨ps,hp,hg,_⟩ := hs.pack hN hR
    (fun z hz hz' => hc.disjoint z (hiR _ hz) (hi _ hz'))
  exact ⟨ps,hF ▸ hp,hg⟩

end
end OddForest
