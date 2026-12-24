import OddForest.Sums
import EvenForest.CycleCore

/-! Successors and predecessors of the contacts of an exterior vertex. The degree-sum test uses the checked path-closing lemma of CycleCore. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z a b u v : Fin n} {U V : WalkList n}


open EvenForest.CycleBound

theorem valence_hits (hv : inside S (verts Q)) (G : Graph n) (x : Fin n) :
    valence G S x ≤ hits (neighbors G x) Q :=
  lenSubset (distinctVertices _) (r:=Q.filter (fun y => decide (neighbors G x y)))
    (fun _ hy => List.mem_filter.mpr
       ⟨hv _ (vertexMem.mp hy).1,decide_eq_true (vertexMem.mp hy).2⟩)

theorem end_limit (hp : longestCycle G (allV n) P) (hq : pathOn G (allV n) Q)
    (hmem : inside (verts P) (verts Q)) (hl : P.length+1=Q.length)
    (ha : Q.head?=some a) (hb : Q.getLast?=some b) :
    ¬adj G a b ∧ valence G (verts P) a+valence G (verts P) b ≤ P.length := by
  have hn := hp.1.1
  constructor
  · intro h
    have := hp.2 _ (kpClose hq ha hb (adjSym h) (by omega))
    omega
  apply Nat.le_of_not_gt
  intro h
  have h1 := valence_hits hmem G a
  have h2 := valence_hits hmem G b
  obtain ⟨R,hR,hR'⟩ := closeHits hq ha hb (by omega) (by omega)
  have := hp.2 R hR
  omega

theorem splice (hp : longestCycle G (allV n) P) (hx : x∉P)
    (h : (U++V).Perm P) (hu : pathOn G (allV n) U) (hv : pathOn G (allV n) V)
    (hh : U.head?=some u) (ht : U.getLast?=some a) (hl : V.head?=some b)
    (hr : V.getLast?=some v) (ha : adj G x a) (hb : adj G x b) :
    ¬adj G u v ∧ valence G (verts P) u + valence G (verts P) v ≤ P.length := by
  have hd := List.nodup_append.mp (h.symm.nodup hp.1.2.1)
  have hn : x ∉ V := fun h' => hx (h.mem_iff.mp (List.mem_append_right _ h'))
  have ht' := pathPrepend hv hl hb trivial hn
  have hdis : apart (verts U) (verts (x::V)) := by
    intro y hy hy'
    rcases List.mem_cons.mp hy' with rfl|hy'
    · exact hx (h.mem_iff.mp (List.mem_append_left _ hy))
    exact hd.2.2 y hy y hy' rfl
  have hq := kpJoin hu ht' ht rfl (adjSym ha) hdis
  have he := List.perm_middle (a:=x) (l₁:=U) (l₂:=V)
  apply end_limit hp hq
  · intro y hy
    exact he.mem_iff.mpr (List.mem_cons_of_mem x (h.mem_iff.mpr hy))
  · have := h.length_eq
    simp at this ⊢;omega
  · simp [List.head?_append,hh]
  · obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp hr
    rw [←List.cons_append,List.getLast?_append,List.getLast?_append]
    rfl

theorem successors (hp : longestCycle G (allV n) P) (hx : x∉P)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a≠b) (h1 : adj G x a) (h2 : adj G x b) :
    ¬adj G (step P a 1) (step P b 1) ∧
      valence G (verts P) (step P a 1)+valence G (verts P) (step P b 1) ≤ P.length := by
  obtain ⟨U,V,h,hu,hv,hh,ht,hl,hr⟩ := opposite_arcs hp.1 ha hb hne
  exact splice hp hx (((List.reverse_perm V).append_left U).trans h) hu
    (pathReverse hv) hh ht (by rw [List.head?_reverse,hr]) (by rw [List.getLast?_reverse,hl]) h2 h1

theorem predecessors (hp : longestCycle G (allV n) P) (hx : x∉P)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a≠b) (h1 : adj G x a) (h2 : adj G x b) :
    ¬adj G (step P a (P.length-1)) (step P b (P.length-1)) ∧
    valence G (verts P) (step P a (P.length-1))+
      valence G (verts P) (step P b (P.length-1)) ≤ P.length := by
  have hl := hp.1.1
  have hm := hp.1.2.1
  have hne' : step P b (P.length-1)≠step P a (P.length-1) :=
    fun h => hne (step_inj hm (by omega) h.symm)
  obtain ⟨U,V,h,hu,hv,hh,ht,hl',hr⟩ := opposite_arcs hp.1
    (step_mem hb (P.length-1)) (step_mem ha (P.length-1)) hne'
  rw [step_add hm,show P.length-1+1=P.length by omega,step_round] at hh hl'
  exact splice hp hx (((List.reverse_perm U).append_right V).trans h)
    (pathReverse hu) hv (by rw [List.head?_reverse,ht]) (by rw [List.getLast?_reverse,hh])
    hl' hr h2 h1

structure TopSpoke (G : Graph n) (P : WalkList n) (x : Fin n) : Prop where
  longest : longestCycle G (allV n) P
  external : x∉P
  best : ∀ Q, cycleOn G (allV n) Q → Q.length=P.length →
    ∀ y, y∉Q → valence G (verts Q) y ≤ valence G (verts P) x

theorem top_spoke_exists (hp : longestCycle G (allV n) P) (hn : P.length<n) :
    ∃ Q x, TopSpoke G Q x ∧ Q.length=P.length := by
  have hu := cardOutside (verts P)
  rw [cardList hp.1.2.1] at hu
  obtain ⟨x,hx⟩ := cardPos (show 0<card (outside (verts P)) by omega)
  obtain ⟨d,⟨Q,hq,hQ,y,hy,rfl⟩,hb⟩ :=
    attain (fun d => ∃ Q, cycleOn G (allV n) Q ∧ Q.length=P.length ∧
      ∃ y, y∉Q ∧ valence G (verts Q) y=d) n ⟨_,P,hp.1,rfl,x,hx,rfl⟩
      (by rintro _ ⟨Q,hQ,hq,y,hy,rfl⟩;exact cardLe _)
  exact ⟨Q,y,⟨⟨hq,fun R hr => Nat.le_trans (hp.2 _ hr) (Nat.le_of_eq hQ.symm)⟩,hy,
    fun V hv hv' z hz => hb _ ⟨V,hv,hv'.trans hQ,z,hz,rfl⟩⟩,hQ⟩

theorem step_edge (hp : cycleOn G (allV n) P) (ha : a∈P) :
    adj (cycleGraph P) a (step P a 1) :=
  step_adj (G:=cycleGraph P) ⟨hp.1,hp.2.1,fun _ _ => trivial,fun _ h => h⟩ ha

theorem nonconsecutive (hp : longestCycle G (allV n) P) (hx : x∉P) (ha : a ∈ P)
    (h : adj G x a) : ¬adj G x (step P a 1) := by
  intro h'
  obtain ⟨e,he,hg⟩ := step_edge hp.1 ha
  have hm : adj G x e.val.1 ∧ adj G x e.val.2 := by have := pairVertices he;grind
  obtain ⟨Q,hq,hlen⟩ := insertCycle hp.1 hx hg hm.1 hm.2
  have := hp.2 Q hq
  have := hlen.length_eq
  simp at this
  omega

theorem TopSpoke.changed (ht : TopSpoke G P x) (ha : a∈P)
    (hbefore : adj G x (step P a (P.length-1))) (hafter : adj G x (step P a 1)) :
    valence G (verts P) a ≤ valence G (verts P) x := by
  have hp := ht.longest.1
  have hl := hp.1
  obtain ⟨R,he⟩ := List.head?_eq_some_iff.mp (start_head ha)
  have hperm := start_perm P a
  have h1 := start_get_opt ha (show 1<P.length by omega)
  have h2 := start_end ha
  have hq := start_cycle hp a
  rw [he] at hperm h1 h2 hq
  have hlen := hperm.length_eq
  rw [List.length_cons] at hlen
  have hne : R ≠ [] := by intro h;subst R;simp at hlen;omega
  have hf : R.head?=some (step P a 1) := by rw [List.head?_eq_getElem?];exact h1
  have hend (z : Fin n) : (z::R).getLast?=R.getLast? := by cases R <;> first | contradiction | rfl
  rw [hend] at h2
  have hr := kpRight (A:=[a]) (B:=R) (openCycle hq).1 hne
  have hc := kpClose (pathPrepend hr hf hafter trivial
    (fun h => ht.external (hperm.mem_iff.mp (by simp [h]))))
    rfl ((hend x).trans h2) (adjSym hbefore) (by simp;omega)
  have hn : a ∉ x::R := by
    have h0 := (List.nodup_cons.mp hq.2.1).1
    have h1 : a≠x := by intro h;subst x;exact ht.external ha
    simp [h0,h1]
  apply Nat.le_trans _ (ht.best _ hc (by simp [hlen]) a hn)
  apply cardMono
  rintro z ⟨hz,haz⟩
  have h' := hperm.mem_iff.mpr hz
  exact ⟨List.mem_cons_of_mem _ ((List.mem_cons.mp h').resolve_left (adjNe haz).symm),haz⟩

end
end OddForest
