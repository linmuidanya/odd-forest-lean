import OddForest.Fresh

/-! Transport between an arbitrary remaining vertex set and the complete host on its cardinality. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {m : Nat} {ps : List (WalkList n)} {x y : Fin n}


open EvenForest.CycleBound

def pieces (c : Coloring n) (ps : List (WalkList n)) :=
  (ps.flatMap pathEdges).map c

def subhost (c : Coloring n) (S : VSet n) (F : List Nat) :=
  ∃ ps, IsCopy F ps ∧ (pieces c ps).Nodup ∧ inside (verts ps.flatten) S

def indexed (S : VSet n) (i : Fin (card S)) : Fin n := (vertices S).get i

theorem indexed_in (S : VSet n) (i : Fin (card S)) : S (indexed S i) :=
  vertexMem.mp (List.get_mem _ _)

theorem indexed_inj (S : VSet n) (i j : Fin (card S)) (h : indexed S i=indexed S j) : i=j :=
  Fin.ext ((distinctVertices S).eq_of_getElem_eq i.isLt j.isLt h)

theorem indexed_onto (h : S x) : ∃ i, indexed S i=x := List.mem_iff_get.mp (vertexMem.mpr h)

def reindex (c : Coloring n) (S : VSet n) : Coloring (card S) :=
  fun e => col c (indexed S e.val.1) (indexed S e.val.2)

theorem reindex_pair (c : Coloring n) (S : VSet n)
    {i j : Fin (card S)} {e : Edge (card S)} (he : e ∈ edgeBetween i j) :
    reindex c S e = col c (indexed S i) (indexed S j) := by
  unfold reindex
  rcases pairVertices he with h|h
  · rw [h.1,h.2]
  rw [h.1,h.2,colSym]

theorem reindex_list (c : Coloring n) (S : VSet n) (i j : Fin (card S)) :
    (edgeBetween (indexed S i) (indexed S j)).map c =
      (edgeBetween i j).map (reindex c S) := by
  by_cases h : i=j
  · subst j;simp [edgeBetween]
  obtain ⟨e,he⟩ := pairExists h
  obtain ⟨f,hf⟩ := pairExists (x:=indexed S i) (y:=indexed S j)
    (fun h' => h (indexed_inj S i j h'))
  rw [he,hf,List.map_singleton,List.map_singleton,
     reindex_pair c S (show e ∈ edgeBetween i j by simp [he]),
     eqCol c (show f ∈ edgeBetween (indexed S i) (indexed S j) by simp [hf])]

theorem reindex_path (c : Coloring n) (S : VSet n) (P : WalkList (card S)) :
    (pathEdges (P.map (indexed S))).map c=(pathEdges P).map (reindex c S) := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    cases P with
    | nil => rfl
    | cons j P =>
      rw [List.map_cons,List.map_cons,pathEdges,pathEdges,List.map_append,
        List.map_append,reindex_list]
      rw [List.map_cons] at ih
      rw [ih]

theorem lift_subhost (hr : HasRainbowCopy (reindex c S) F) :
    subhost c S F := by
  obtain ⟨ps,⟨hL,hN⟩,hR⟩ := hr
  refine ⟨ps.map (List.map (indexed S)),⟨?_,?_⟩,?_,?_⟩
  · simpa [List.map_map,Function.comp_def] using hL
  · rw [←List.map_flatten]
    exact mappedDistinct hN (fun x _ y _ => indexed_inj S x y)
  · unfold pieces
    rw [List.flatMap_map,List.map_flatMap]
    rw [List.map_flatMap] at hR
    simpa only [reindex_path] using hR
  · rw [←List.map_flatten]
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact indexed_in S i

theorem index_palette (c : Coloring n) (S : VSet n) :
    (colors c (endsIn S)).length ≤ UsesColors (reindex c S) := by
  rw [←paletteSize]
  apply lenSubset (distinctErase _)
  intro i hi
  obtain ⟨e,⟨hx,hy⟩,rfl⟩ := (memColors _).mp hi
  obtain ⟨u,hu⟩ := indexed_onto hx
  obtain ⟨v,hv⟩ := indexed_onto hy
  have hne : u≠v := by
    have h : e.val.1≠e.val.2 := adjNe (edgeAdj (G:=complete n) (e:=e) trivial)
    intro he;subst v;exact h (hu.symm.trans hv)
  obtain ⟨f,hf⟩ := getEdge hne
  apply (memColors _).mpr
  exact ⟨f,trivial,by rw [reindex_pair c S hf,hu,hv,
    eqCol c (show e∈edgeBetween e.val.1 e.val.2 by simp [edgeBetween,e.property])]⟩

theorem restrict_palette (hr : rainbow c G) (hi : subgraph G (endsIn S)) :
    size G ≤ UsesColors (reindex c S) := by
  apply Nat.le_trans _ (index_palette c S)
  have h : ((edges G).map c).length ≤ (colors c (endsIn S)).length := by
    apply lenSubset hr
    intro i hi'
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi'
    exact (memColors _).mpr ⟨e,hi e ((memEdges _).mp he),rfl⟩
  rwa [List.length_map] at h

theorem force_subhost (h : antiRamsey (card S) F < UsesColors (reindex c S)) :
    subhost c S F := by
  apply lift_subhost
  apply Classical.byContradiction
  intro hav
  exact Nat.not_le_of_gt h (arWitness hav)

theorem force_from_graph (hr : rainbow c G) (hi : subgraph G (endsIn S))
    (h : antiRamsey (card S) F < size G) : subhost c S F :=
  force_subhost (Nat.lt_of_lt_of_le h (restrict_palette hr hi))

end
end OddForest
