import OddForest.Subhost
import OddForest.Degrees

/-! Simultaneous deletion and color identification on the actual host. The remaining forest is supplied by the definition of the anti-Ramsey number. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H : List Nat} {x y z : Fin n} {e f : Edge n} {ps : List (WalkList n)}


def collapsed (c : Coloring n) (G : Graph n) (S : VSet n) : Coloring n :=
  fun e => if ∃ f, G f ∧ ¬endsIn S f ∧ c f=c e then 0 else c e+1

theorem collapse_off (c : Coloring n) (he : G e) (hn : ¬endsIn S e) :
    collapsed c G S e=0 := by
  unfold collapsed
  exact ite_eq_left ⟨e,he,hn,rfl⟩

theorem collapse_on (hr : rainbow c G) (he : induced G S e) :
    collapsed c G S e=c e+1 := by
  unfold collapsed
  apply ite_eq_right
  rintro ⟨f,hf,hf',hc⟩
  exact hf' ((repInject hr he.1 hf hc.symm) ▸ he.2)

theorem collapse_same (c : Coloring n) (G : Graph n) (S : VSet n) (h : c e=c f) :
    collapsed c G S e=collapsed c G S f := by unfold collapsed;rw [h]

theorem collapse_rainbow (hr : rainbow c G) (S : VSet n) :
    rainbow (collapsed c G S) (induced G S) := by
  apply mappedDistinct (edgeListNodup _)
  intro e he f hf h
  have he' := (memEdges e).mp he
  have hf' := (memEdges f).mp hf
  rw [collapse_on hr he',collapse_on hr hf'] at h
  exact repInject hr he'.1 hf'.1 (Nat.succ.inj h)

theorem collapse_recover (hr : (pieces (collapsed c G S) ps).Nodup)
    (hn : ps.flatten.Nodup) :
    (pieces c ps).Nodup ∧ ∃ i, ∀ e, G e → ¬endsIn S e → c e≠i → c e∉pieces c ps := by
  constructor
  · apply mappedDistinct (copyDistinct hn)
    intro e he f hf h
    exact injectList hr he hf (collapse_same _ _ _ h)
  by_cases h : ∃ f, f∈ps.flatMap pathEdges ∧ collapsed c G S f=0
  · obtain ⟨f,hf,hf'⟩ := h
    refine ⟨c f,?_⟩
    intro e he he' hc hi
    obtain ⟨g,hg,hg'⟩ := List.mem_map.mp hi
    have heq := (collapse_same c G S hg').trans ((collapse_off c he he').trans hf'.symm)
    exact hc (hg'.symm.trans (congrArg c (injectList hr hg hf heq)))
  refine ⟨0,?_⟩
  intro e he he' _ hi
  obtain ⟨g,hg,hg'⟩ := List.mem_map.mp hi
  exact h ⟨g,hg,(collapse_same c G S hg').trans (collapse_off c he he')⟩

theorem reserve_pieces (hr : rainbow c G) (hs : antiRamsey (card S) H < countIn G S) :
    ∃ ps i, IsCopy H ps ∧ inside (verts ps.flatten) S ∧ (pieces c ps).Nodup ∧
      ∀ e, G e → ¬endsIn S e → c e≠i → c e∉pieces c ps := by
  obtain ⟨ps,hc,hp,hi⟩ := force_from_graph (collapse_rainbow hr S) (fun _ h => h.2) hs
  obtain ⟨hn,i,hcol⟩ := collapse_recover hp hc.2
  exact ⟨ps,i,hc,hi,hn,hcol⟩

theorem rainbow_permute (h : F.Perm H) (hr : HasRainbowCopy c F) : HasRainbowCopy c H := by
  apply rainbowContain _ hr
  intro m ps hc
  exact permCopy h ⟨ps,hc,fun _ h => h⟩

theorem prepend_rainbow (hc : IsCopy F ps) (hn : (pieces c ps).Nodup)
    (hp : P.Nodup) (hd : apart (verts P) (verts ps.flatten))
    (hr : ((pathEdges P).map c).Nodup)
    (hf : ∀ e, e∈pathEdges P → c e∉pieces c ps) : HasRainbowCopy c (P.length::F) := by
  refine ⟨P::ps,⟨?_,?_⟩,?_⟩
  · rw [List.map_cons,hc.1]
  · rw [List.flatten_cons,List.nodup_append]
    exact ⟨hp,hc.2,by rintro x hx _ hy rfl;exact hd x hx hy⟩
  rw [List.flatMap_cons,List.map_append,List.nodup_append]
  refine ⟨hr,hn,?_⟩
  rintro i hi j hj rfl
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  exact hf e he hj

theorem restore_component {k : Nat} (hperm : (k::H).Perm F) (hav : avoids c F)
    (hr : rainbow c G) (hs : antiRamsey (card S) H < countIn G S)
    (supply : ∀ U, inside U S → card U=H.sum → ∀ i : Nat,
      ∃ P, pathOn G (outside U) P ∧ P.length=k ∧
        ∀ e, e∈pathEdges P → ¬endsIn S e ∧ c e≠i) : False := by
  obtain ⟨ps,i,hc,hi,hn,hcol⟩ := reserve_pieces hr hs
  have hsize : card (verts ps.flatten)=H.sum := by rw [cardList hc.2,List.length_flatten,hc.1]
  obtain ⟨P,hp,rfl,hp'⟩ := supply _ hi hsize i
  have ha := hp.2.2.2
  apply hav
  apply rainbow_permute hperm
  apply prepend_rainbow hc hn hp.2.1 (fun _ h => hp.2.2.1 _ h)
  · apply mappedDistinct (pathDistinct hp.2.1)
    exact fun e he f hf => repInject hr (ha e he) (ha f hf)
  exact fun e he => hcol e (ha e he) (hp' _ he).1 (hp' _ he).2

theorem available_after_one (hr : rainbow c G) (S : VSet n) (x : Fin n) (i : Nat) :
    valence G S x ≤ valence (EvenForest.discard c G [i]) S x + 1 := by
  let A := contacts G S x
  let B := contacts (EvenForest.discard c G [i]) S x
  have hi : inside B A := by
    rintro z ⟨hz,f,hf,hg,_⟩;exact ⟨hz,f,hf,hg⟩
  have h' (v : Fin n) (hv : diff A B v) : ∃ e, e∈edgeBetween x v ∧ G e ∧ c e=i := by
    obtain ⟨⟨hv,f,hf,hg⟩,hn⟩ := hv
    refine ⟨f,hf,hg,?_⟩
    apply Classical.byContradiction;intro hc
    exact hn ⟨hv,f,hf,hg,by simp [hc]⟩
  have h1 : card (diff A B)≤1 := by
    apply Nat.le_of_not_gt;intro h
    obtain ⟨a,b,ha,hb,hne⟩ := twoIn h
    obtain ⟨e,he,hge,hce⟩ := h' a ha
    obtain ⟨f,hf,hgf,hcf⟩ := h' b hb
    obtain rfl := repInject hr hge hgf (hce.trans hcf.symm)
    have := pairVertices he;have := pairVertices hf
    grind
  change card A≤card B+1
  have := card_diff hi
  omega

theorem triple_restore (hperm : (3::H).Perm F) (hav : avoids c F)
    (hr : rainbow c G) (hs : antiRamsey (card S) H < countIn G S)
    (hx : ¬S x)
    (supply : ∀ U, inside U S → card U=H.sum → 3≤valence G (outside U) x) : False := by
  apply restore_component hperm hav hr hs
  intro U hi hu i
  have h1 := supply U hi hu
  have h2 := available_after_one hr (outside U) x i
  obtain ⟨a,b,ha,hb,ha',hb',hne⟩ := twoAdj
    (show 2≤valence (EvenForest.discard c G [i]) (outside U) x by omega)
  have hp := threePath (adjSym ha') hb' hne
  have hh : inside (verts [a,x,b]) (outside U) := by
    have hx' : outside U x := fun h => hx (hi x h)
    intro y h; simp [verts] at h;grind
  refine ⟨[a,x,b],⟨hp.1,hp.2.1,hh,fun e he => (hp.2.2.2 _ he).1⟩,rfl,?_⟩
  intro e he
  have hb'' := (hp.2.2.2 e he).2
  refine ⟨?_,fun h => hb'' (by simp [h])⟩
  intro hs'
  have hinc : incident e x := by
    simp only [pathEdges,List.mem_append,List.not_mem_nil,or_false] at he
    exact he.elim (fun h => (pairEnds h).2.1) (fun h => (pairEnds h).1)
  exact hx (hinc.elim (fun h => h ▸ hs'.1) (fun h => h ▸ hs'.2))

end
end OddForest
