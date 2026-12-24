import OddForest.Prefix
import OddForest.Transition

/-!
# Representatives and cycle joins (Section 2)

Choosing a representative maximizing the number of connected vertex pairs
implements the only property of component minimization needed in the paper.
A host edge across a closed cut has a color absent from *every* cycle.
-/

namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G H : Graph n}
  {P Q : WalkList n} {S : VSet n} {x y : Fin n} {e f : Edge n}

def Closed (G : Graph n) (S : VSet n) := ∀ x y, S x → adj G x y → S y
def reached (G : Graph n) : Graph n :=
  fun f => ∀ S, Closed G S → (S f.val.1 ↔ S f.val.2)

structure Optimal (c : Coloring n) (G : Graph n) : Prop where
  repr : rep c G
  best : ∀ H, rep c H → size (reached H) ≤ size (reached G)

theorem optimal_exists (c : Coloring n) : ∃ G, Optimal c G := by
  obtain ⟨G,hr⟩ := getRep c
  obtain ⟨k,⟨R,hR,rfl⟩,hmax⟩ := attain
    (fun j => ∃ H, rep c H ∧ size (reached H) = j)
    (size (complete n)) ⟨_,G,hr,rfl⟩ (by
      rintro _ ⟨H,_,rfl⟩
      exact lenSubset (edgeListNodup _) (fun _ _ => (memEdges _).mpr trivial))
  exact ⟨R,hR,fun H h => hmax _ ⟨_,h,rfl⟩⟩

theorem size_strict (hi : subgraph G H) (hh : H f) (hn : ¬ G f) : size G < size H := by
  have hd : (f :: edges G).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hn ((memEdges _).mp h), edgeListNodup _⟩
  have h := lenSubset hd (r := edges H) (by
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact (memEdges _).mpr hh
    exact (memEdges _).mpr (hi e ((memEdges _).mp h)))
  exact h

theorem cycleEndpoints (_hp : cycleOn G (allV n) P) (he : cycleGraph P e) :
    e.val.1 ∈ P ∧ e.val.2 ∈ P := by
  have h (u : Fin n) (hu : incident e u) : u ∈ P := by
    have hx := pathEnds (p:=P ++ P.take 1) he u hu
    exact (List.mem_append.mp hx).elim id (fun h => (List.take_sublist 1 P).subset h)
  exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩

theorem reach_after_swap (hr : rep c G) (hp : cycleOn G (allV n) P)
    (hf : cycleGraph P f) (he : c f = c e) :
    subgraph (reached G) (reached (swapIn c G e)) := by
  obtain ⟨Q,hq,hperm⟩ := cycleAvoidColor hp hr e
  have hh := cycleEndpoints hp hf
  have hu := hperm.mem_iff.mp hh.1
  have hv := hperm.mem_iff.mp hh.2
  intro g hg S hs
  apply hg S
  rintro i j hi ⟨a,ha,hga⟩
  by_cases heq : c a = c e
  · have he' := repInject hr.1 hga (hp.2.2.2 _ hf) (heq.trans he.symm)
    subst a
    have hm : i ∈ Q ∧ j ∈ Q := by
      rcases pairVertices ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hu,hv⟩
      exact ⟨hv,hu⟩
    exact propagate (pathVertexConnected hq) hm.1 hi
      (fun i j h _ _ a => hs i j h a) j hm.2
  exact hs i j hi ⟨a,ha,Or.inr ⟨hga,heq⟩⟩

theorem across_cycle (ho : Optimal c G) (hs : Closed G S) (hx : S x) (hy : ¬ S y)
    (he : e ∈ edgeBetween x y) (hp : cycleOn G (allV n) P) (hf : cycleGraph P f) :
    c f ≠ c e := by
  intro hz
  have he' : ¬reached G e := by
    intro hr
    have heq := hr S hs
    rcases pairVertices he with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2] at heq
      exact hy (heq.mp hx)
    rw [h1,h2] at heq
    exact hy (heq.mpr hx)
  have hnew : reached (swapIn c G e) e := by
    intro U hu
    have ha : adj (swapIn c G e) e.val.1 e.val.2 := edgeAdj (Or.inl rfl)
    exact ⟨fun h => hu _ _ h ha,fun h => hu _ _ h (adjSym ha)⟩
  exact Nat.not_le_of_gt (size_strict (reach_after_swap ho.repr hp hf hz) hnew he')
    (ho.best _ (exchange ho.repr e))

theorem across_preserves (ho : Optimal c G) (hs : Closed G S) (hx : S x)
    (hy : ¬ S y) (he : e ∈ edgeBetween x y) (hp : cycleOn G (allV n) P) :
    cycleOn (swapIn c G e) (allV n) P := by
  exact ⟨hp.1,hp.2.1,hp.2.2.1,fun f hf =>
    Or.inr ⟨hp.2.2.2 f hf,across_cycle ho hs hx hy he hp hf⟩⟩

theorem path_short (hav : avoids c F) (hr : rep c G) (hpos : 0 < F.sum)
    (hp : pathOn G S P) : P.length < F.sum := by
  apply Nat.lt_of_not_ge
  intro h
  exact hav (rainbowContain (cutAll F) (repCopy hr (copyPath (pathLengthDown hp hpos h))))

theorem join_length (hav : avoids c F) (hr : rep c G) (hpos : 0 < F.sum)
    (hp : cycleOn G (allV n) P) (hx : x ∈ P)
    (hq : pathOn G S Q) (hy : Q.head? = some y)
    (hd : ∀ z ∈ Q, z ∉ P) (ha : adj G x y) :
    P.length + Q.length < F.sum := by
  obtain ⟨R,hR,hperm,hhead⟩ := cycleStart hp hx
  have ht : pathOn G (allV n) (R.reverse ++ Q) := by
    refine ⟨by simp [hq.1],List.nodup_append.mpr ⟨(pathReverse hR).2.1,hq.2.1,?_⟩,
      fun _ _ => trivial,linkJoin (pathReverse hR).2.2.2 hq.2.2.2
        (by rw [List.getLast?_reverse,hhead]) hy ha⟩
    rintro i hi j hj rfl
    exact hd _ hj (hperm.mem_iff.mpr (List.mem_reverse.mp hi))
  have h := path_short hav hr hpos ht
  rwa [List.length_append,List.length_reverse,← hperm.length_eq] at h

theorem exit_closed (h : ¬Closed G S) : ∃ a b, S a ∧ adj G a b ∧ ¬ S b := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro a b ha hab
  exact Classical.byContradiction (fun hb => hn ⟨a,b,ha,hab,hb⟩)

theorem cycle_room (hav : avoids c F) (ho : Optimal c G) (hpos : 0 < F.sum)
    (hn : F.sum ≤ n) (hp : cycleOn G (allV n) P) : P.length + 2 ≤ F.sum := by
  have hl := path_short hav ho.repr hpos (openCycle hp).1
  have hu := cardOutside (verts P)
  rw [cardList hp.2.1] at hu
  obtain ⟨y,hy⟩ := cardPos (by omega : 0 < card (outside (verts P)))
  by_cases h : Closed G (verts P)
  · obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (l:=P) (by have := hp.1;omega)
    obtain ⟨e,he⟩ := pairExists (x:=x) (y:=y) (fun h => hy (h ▸ hx))
    have hm : e ∈ edgeBetween x y := by simp [he]
    have hcy := across_preserves ho h hx hy hm hp
    have := join_length hav (exchange ho.repr e) hpos hcy hx
      (pathSingleton _ (S:=allV n) (x:=y) trivial) rfl (by simpa [outside,verts] using hy)
      ⟨e,hm,Or.inl rfl⟩
    simp at this; omega
  obtain ⟨x,y,hx,ha,hy⟩ := exit_closed h
  have := join_length hav ho.repr hpos hp hx (pathSingleton _ (S:=allV n) (x:=y) trivial)
    rfl (by simpa [outside,verts] using hy) ha
  simp at this; omega

theorem disjoint_cycles (hav : avoids c F) (ho : Optimal c G) (hpos : 0 < F.sum)
    (hp : cycleOn G (allV n) P) (hq : cycleOn G (allV n) Q)
    (hd : ∀ z ∈ Q, z ∉ P) : P.length + Q.length < F.sum := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l:=Q) (by have := hq.1;omega)
  obtain ⟨U,hU,hu⟩ := componentAt G (S:=outside (verts P)) (x:=y) (hd _ hy)
  by_cases h : Closed G U
  · obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (l:=P) (by have := hp.1;omega)
    have hn : ¬ U x := fun h => hU.1 _ h hx
    obtain ⟨e,he⟩ := pairExists (x:=y) (y:=x) (fun h => hn (h ▸ hu))
    have hm : e ∈ edgeBetween y x := by simp [he]
    have hc := across_preserves ho h hu hn hm hp
    have hc' := across_preserves ho h hu hn hm hq
    obtain ⟨R,hR,hperm,hh⟩ := cycleStart hc' hy
    rw [hperm.length_eq]
    exact join_length hav (exchange ho.repr e) hpos hc hx hR hh
      (fun z hz => hd z (hperm.mem_iff.mpr hz)) (adjSym ⟨e,hm,Or.inl rfl⟩)
  obtain ⟨v,x,hv,ha,hx⟩ := exit_closed h
  have hmem : x ∈ P := Classical.byContradiction (fun hn => hx (hU.2.2 v x hv hn ha))
  obtain ⟨K,hK,hh,ht⟩ := hU.2.1.2 _ _ hv hu
  obtain ⟨R,hR,hhead,hl,hi⟩ := pathToCycle hq hy K hK ht
  have hr : ∀ z ∈ R, z ∉ P := by
    intro z hz
    exact (hi z hz).elim (hd _) (fun hm => hU.1 _ (hK.2.2.1 _ hm))
  have he := join_length hav ho.repr hpos hp hmem hR (hhead.trans hh) hr (adjSym ha)
  omega

end
end OddForest
