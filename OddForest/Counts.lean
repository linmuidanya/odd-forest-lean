import OddForest.Range
import EvenForest.CycleChords

/-! Elementary bounds on the edges incident with a cycle and its exterior. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n}
  {P Q : WalkList n} {S B X Y : VSet n} {x y z : Fin n}

def valence (G : Graph n) (S : VSet n) (x : Fin n) :=
  card (n:=n) (fun y => S y ∧ adj G x y)

theorem twoIn (h : 2 ≤ card S) : ∃ x y, S x ∧ S y ∧ x ≠ y := by
  have h' := distinctVertices S
  change 2 ≤ (vertices S).length at h
  generalize he : vertices S = xs at h h'
  match xs with
  | [] | [_] => simp at h
  | x::y::xs =>
    exact ⟨x,y,vertexMem.mp (by rw [he];simp),vertexMem.mp (by rw [he];simp),
      fun hh => (List.nodup_cons.mp h').1 (by simp [hh])⟩

theorem twoAdj (h : 2 ≤ valence G S x) :
    ∃ y z, S y ∧ S z ∧ adj G x y ∧ adj G x z ∧ y ≠ z := by
  obtain ⟨v,w,⟨hv,hv'⟩,⟨hw,hw'⟩,hne⟩ := twoIn (S:=fun u => S u ∧ adj G x u) h
  exact ⟨v,w,hv,hw,hv',hw',hne⟩

theorem cut_le {k : Nat} {X : VSet n} (G : Graph n) (hd : apart X Y)
    (h : ∀ x, X x → valence G Y x ≤ k) :
    size (bipart G X Y) ≤ card X * k := by
  by_cases hh : 0 < card X
  · obtain ⟨x,hx⟩ := cardPos hh
    have h' := cut_le G (X:=without X x) (fun i hi => hd i hi.1)
       (fun i hi => h i hi.1)
    rw [fklvSplit G hd hx,←removeOneCard hx,Nat.succ_mul]
    exact Nat.add_le_add h' (h x hx)
  have hzero := bipartMax G hd
  rw [show card X = 0 by omega,Nat.zero_mul] at hzero ⊢
  exact hzero
termination_by card X
decreasing_by have := removeOneCard hx;omega

theorem cut_parts (G : Graph n) (S : VSet n) :
    size G = countIn G S + countIn G (outside S) + size (bipart G (outside S) S) := by
  let H : Graph n := fun e => induced G S e ∨ induced G (outside S) e
  have h : size H = countIn G S + countIn G (outside S) := by
    apply splitSize H (induced G S) (induced G (outside S))
    · intro e; rfl
    intro e he hf
    exact hf.2.1 he.2.1
  rw [←h]
  apply splitSize
  · intro e
    unfold H induced endsIn bipart outside
    grind
  intro e
  unfold H induced endsIn bipart outside
  grind

theorem add_count (G : Graph n) (hx : ¬ S x) :
    countIn G (fun v => S v ∨ v=x) = countIn G S + valence G S x := by
  let X : VSet n := fun z => z=x
  have hd : apart X S := fun z hz h => hx ((show z=x from hz) ▸ h)
  have hc := fklvSplit G hd (x:=x) rfl
  have h0 : card (without X x) = 0 := by
    have ha := removeOneCard (X:=X) (x:=x) rfl
    have hb : card X = 1 := by
      rw [show X=verts [x] by funext; simp [X,verts],cardList (p:=[x]) (by simp)]
      rfl
    omega
  have hzero := bipartMax G (X:=without X x) (Y:=S) (fun _ h => hd _ h.1)
  rw [h0,Nat.zero_mul] at hzero
  have hs : size (bipart G X S) = valence G S x := by
    unfold valence
    omega
  rw [←hs]
  apply splitSize
  · intro e
    have hh := e.property
    have hn : e.val.1 ≠ e.val.2 := by omega
    unfold induced endsIn bipart X
    grind
  intro e
  unfold induced endsIn bipart X
  grind

theorem lost_identity (G : Graph n) (S : VSet n) :
    countIn G S + missing G S = chooseTwo (card S) := by
  have := countIn_bound G S
  unfold missing;omega

/-- Wang's host wedge (`EvenForest.denseCorePath`) works for odd total
order as well. We use a crossing with at least one new color, so only
one representative edge on the core can be lost. -/
theorem corePath (hr : rep c G) (hn : card S+2 ≤ n) (hs : 4 ≤ card S)
    (hq : chooseTwo (card S)+2 ≤ UsesColors c) (hd : missing G S ≤ card S-4) :
    HasRainbowCopy c [card S+2] := by
  obtain ⟨x,y,z,i,j,hx,hy,hz,⟨e,he,rfl⟩,⟨f,hf,rfl⟩,hne,ho⟩ :=
    incidentChoice (S := S) (c := c) hn (by omega) hq
  obtain ⟨R,hR,hE,hF,hsub⟩ := restoreDistinct hr.1 hne
  -- At most one edge of the representative on S can have either reserved color.
  obtain ⟨g,hg⟩ : ∃ g, ∀ a, induced G S a → c a ∈ [c e,c f] → a = g := by
    rcases ho with ho|ho
    · obtain ⟨g,hg,hc⟩ := hr.2 f
      refine ⟨g, ?_⟩
      rintro a ⟨hG,hS⟩ hmem
      rcases List.mem_cons.mp hmem with h'|h'
      · exact False.elim (ho ((memColors _).mpr ⟨a,⟨trivial,hS⟩,h'⟩))
      exact repInject hr.1 hG hg ((List.mem_singleton.mp h').trans hc.symm)
    obtain ⟨g,hg,hc⟩ := hr.2 e
    refine ⟨g, ?_⟩
    rintro a ⟨hG,hS⟩ hmem
    rcases List.mem_cons.mp hmem with h'|h'
    · exact repInject hr.1 hG hg (h'.trans hc.symm)
    exact False.elim (ho ((memColors _).mpr ⟨a,⟨trivial,hS⟩,List.mem_singleton.mp h'⟩))
  let H := discard c G [c e,c f]
  have hle : countIn G S ≤ countIn H S + 1 := by
    apply lenSubset (edgeListNodup (induced G S)) (r := g :: edges (induced H S))
    intro a ha
    have hA := (memEdges a).mp ha
    by_cases h : c a ∈ [c e,c f]
    · exact List.mem_cons.mpr (Or.inl (hg a hA h))
    exact List.mem_cons_of_mem _ ((memEdges _).mpr ⟨⟨hA.1,h⟩,hA.2⟩)
  have md : missing H S ≤ card S-3 := by
    unfold missing at hd ⊢
    omega
  obtain ⟨P,hp,hl⟩ := denseHamilton (G := H) (S := S) (by omega) md
  have hmem : z ∈ P := by
    apply Classical.byContradiction
    intro h
    have hh := cardStrict hp.2.2.1 hz h
    rw [cardList hp.2.1,hl] at hh
    omega
  have hc : cycleOn R (allV n) P :=
    ⟨hp.1,hp.2.1,fun _ _ => trivial,fun a ha => hsub a (hp.2.2.2 a ha)⟩
  have hx' : x ∉ P := fun h => hx (hp.2.2.1 _ h)
  have hy' : y ∉ P := fun h => hy (hp.2.2.1 _ h)
  have h := attachTwice hc hx' hy' hmem ⟨e,he,hE⟩ ⟨f,hf,hF⟩
  rw [hl] at h
  exact repCopy hR (copyPath h)


theorem dense_obstruction (hav : avoids c F) (hr : rep c G)
    (hn : F.sum ≤ n) (he : UsesColors c = forcing F n)
    (hs : 4 ≤ card S) (hk : card S+2 = F.sum) :
    card S ≤ missing G S + 3 := by
  apply Nat.le_of_not_gt
  intro hbad
  have hq : chooseTwo (card S)+2 ≤ UsesColors c := by
    rw [he];unfold forcing target
    rw [show F.sum-2=card S by omega];omega
  have h := corePath hr (by omega) hs hq (by omega)
  rw [hk] at h
  exact hav (rainbowContain (cutAll F) h)

theorem spoke_bound (hp : longestCycle G (allV n) P) (hx : x ∉ P) :
    2*valence G (verts P) x ≤ P.length :=
  CycleBound.outerBound hp trivial hx

theorem spoke_max (hp : longestCycle G (allV n) P) (h : P.length < n) :
    ∃ x, x ∉ P ∧ 2*valence G (verts P) x ≤ P.length ∧
      size (bipart G (outside (verts P)) (verts P)) ≤
        card (outside (verts P)) * valence G (verts P) x := by
  have hc := cardOutside (verts P)
  rw [cardList hp.1.2.1] at hc
  obtain ⟨y,hy⟩ := cardPos (by omega : 0 < card (outside (verts P)))
  obtain ⟨_,⟨x,hx,rfl⟩,hmax⟩ := attain
    (fun t => ∃ z, z ∉ P ∧ valence G (verts P) z = t) n ⟨_,y,hy,rfl⟩
    (by rintro _ ⟨_,_,rfl⟩;exact cardLe _)
  exact ⟨x,hx,spoke_bound hp hx,cut_le G (fun _ h h' => h h')
    (fun z hz => hmax _ ⟨z,hz,rfl⟩)⟩

end
end OddForest
