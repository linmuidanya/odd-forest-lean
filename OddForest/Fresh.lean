import OddForest.Last
import EvenForest.CycleStars

/-! An exterior edge at circumference N−3 fixes its color at both endpoints. A second exterior representative is impossible. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {e f : Edge n}

open EvenForest.CycleBound

theorem exterior_color (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : cycleOn G (allV n) P) (hl : P.length+3=F.sum)
    (hx : x∉P) (hy : y∉P) (hz : z∉P) (hf : f ∈ edgeBetween x y) (hg : G f)
    (he : e ∈ edgeBetween x z) : c f=c e := by
  by_cases h : y=z
  · subst z;rw [eqCol c hf,eqCol c he]
  apply Classical.byContradiction
  intro hcol
  obtain ⟨Q,hq,hperm⟩ := cycleAvoidColor hp hr e
  have ha : adj (swapIn c G e) x y := ⟨f,hf,Or.inr ⟨hg,hcol⟩⟩
  have hb : adj (swapIn c G e) x z := ⟨e,he,Or.inl rfl⟩
  have hd : apart (verts [y,x,z]) (verts Q) := by
    intro v hv hv'
    have h' := hperm.mem_iff.mpr hv'
    simp [verts] at hv
    grind
  exact hav (repCopy (exchange hr e) (two_pieces hk (threePath (adjSym ha) hb h) hq hd
    rfl (by rw [←hperm.length_eq,hl])))

theorem exterior_unique (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : cycleOn G (allV n) P) (hl : P.length+3=F.sum)
    (hf : induced G (outside (verts P)) f) (he : induced G (outside (verts P)) e) : f=e := by
  have he' : e ∈ edgeBetween e.val.1 e.val.2 := by simp [edgeBetween,e.property]
  have hf' : f ∈ edgeBetween f.val.1 f.val.2 := by simp [edgeBetween,f.property]
  apply repInject hr.1 hf.1 he.1
  by_cases h : f.val.1 = e.val.1
  · rw [←h] at he'
    exact exterior_color hav hr hk hp hl hf.2.1 hf.2.2 he.2.2 hf' hf.1 he'
  obtain ⟨a,ha⟩ := getEdge h
  have h1 := exterior_color hav hr hk hp hl hf.2.1 hf.2.2 he.2.1 hf' hf.1 ha
  rw [betweenSym] at ha
  have h2 := exterior_color hav hr hk hp hl he.2.1 he.2.2 hf.2.1 he' he.1 ha
  exact h1.trans h2.symm

theorem exterior_one (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : cycleOn G (allV n) P) (hl : P.length+3=F.sum) :
    countIn G (outside (verts P)) ≤ 1 := by
  let H := induced G (outside (verts P))
  show (edges H).length ≤ 1
  by_cases h : edges H=[]
  · simp [h]
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ h
  apply lenSubset (r:=[e]) (edgeListNodup H)
  intro f hf
  exact List.mem_singleton.mpr (exterior_unique hav hr hk hp hl
     ((memEdges _).mp hf) ((memEdges _).mp he))

theorem exterior_exists {S : VSet n} (h : 0<countIn G S) :
    ∃ x y, S x ∧ S y ∧ adj G x y := by
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos
    (show 0<(edges (induced G S)).length from h)
  obtain ⟨h1,h2,h3⟩ := (memEdges e).mp he
  exact ⟨_,_,h2,h3,edgeAdj h1⟩

theorem valence_lower (hd : apart S T) (h : ∀ z, S z → valence G T z ≤ 1)
    (hc : card S ≤ size (bipart G S T)) (hx : S x) :
    ∃ y, T y ∧ adj G x y := by
  apply cardPos (S:=fun z => T z ∧ adj G x z)
  have h1 := cut_le G (X:=without S x) (Y:=T) (fun a ha => hd a ha.1) (fun a ha => h a ha.1)
  rw [fklvSplit G hd hx,←removeOneCard hx] at hc
  omega

theorem two_triples_counts (hf : IsOddLinearForest F) (hs : F.sum=6)
    (hav : avoids c F) (hr : rep c G) (he : UsesColors c=forcing F n)
    (hp : longestCycle G (allV n) P) (hl : P.length=3) :
    (∃ x y, x ∉ P ∧ y ∉ P ∧ adj G x y) ∧
    ∀ x, x ∉ P → ∃ a, a ∈ P ∧ adj G x a := by
  have hq := hf.1
  have hh := hf.order
  have := hf.pos
  have hk := triple_mem hf (by omega)
  have hb := cover_step ((repSize hr).trans he)
  rw [show hubs F=1 by omega,cover,Nat.one_mul,show chooseTwo (1+1)=1 by decide] at hb
  have hw := cardOutside (verts P)
  rw [cardList hp.1.2.1] at hw
  have h := cycle_accounts G hp.1
  rw [hl,show chooseTwo 3=3 by decide] at h
  have h1 := exterior_one hav hr hk hp.1 (by omega)
  have hd : apart (outside (verts P)) (verts P) := fun _ h h' => h h'
  have hu : ∀ x, outside (verts P) x → valence G (verts P) x ≤ 1 := by
    intro x hx
    have := spoke_bound hp hx
    omega
  have ht := cut_le G hd hu
  exact ⟨exterior_exists (S:=outside (verts P)) (by omega),fun _ hx =>
    valence_lower (T:=verts P) hd hu (by omega) hx⟩

end
end OddForest
