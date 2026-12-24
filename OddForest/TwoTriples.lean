import OddForest.Fresh

/-! The two-triple base, without importing a separate anti-Ramsey theorem. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z a b d : Fin n} {e f : Edge n}


open EvenForest.CycleBound

theorem avoidance_six (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hl : F.sum=6) {x y z u v w : Fin n}
    (h1 : adj G x y) (h2 : adj G y z) (h3 : adj G u v) (h4 : adj G v w)
    (hx : x ≠ z) (hu : u ≠ w) (hd : apart (verts [x,y,z]) (verts [u,v,w])) : False :=
  hav (repCopy hr (two_pieces hk (threePath h1 h2 hx) (threePath h3 h4 hu) hd rfl
    (by rw [hl];rfl)))

theorem after_first (hp : cycleOn G (allV n) P) (hl : P.length=3) (ha : a ∈ P) :
    ∃ b d, b ∈ P ∧ d ∈ P ∧ b≠a ∧ d≠a ∧ adj G b d ∧ ∀ x ∈ P, x=a ∨ x=b ∨ x=d := by
  obtain ⟨Q,hq,he,hstart⟩ := cycleStart hp ha
  have hlen : Q.length=3 := he.length_eq.symm.trans hl
  obtain ⟨b,d,hbd⟩ : ∃ b d, Q=[a,b,d] := by
    match Q with
    | u::b::d::[] => obtain rfl := Option.some.inj hstart;exact ⟨b,d,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hlen
  subst Q
  have hd := hq.2.1
  simp at hd
  obtain ⟨e,he',hf⟩ := indexAdj (i:=1) hq.2.2.2 hq.2.1 (x:=b) (y:=d) rfl rfl
  refine ⟨b,d,he.mem_iff.mpr (by simp),he.mem_iff.mpr (by simp),?_,?_,⟨_,he',hf⟩,?_⟩
  · grind
  · grind
  intro x hx
  simpa using he.mem_iff.mp hx

theorem same_root (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hs : F.sum=6) (hp : cycleOn G (allV n) P) (hl : P.length=3)
    (hx : x ∉ P) (hy : y ∉ P) (hz : z ∉ P) (hxz : z≠x) (hyz : z≠y)
    (hxy : adj G x y) (ha : a∈P) (hb : b∈P) (h1 : adj G x a) (h2 : adj G z b) :
    b=a := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,v,hu,hv,hu',hv',huv,hall⟩ := after_first hp hl ha
  obtain ⟨w,hw,hw',hbw⟩ : ∃ w, w∈P ∧ w≠a ∧ adj G b w := by
    rcases hall b hb with h'|rfl|rfl
    · contradiction
    · exact ⟨v,hv,hv',huv⟩
    · exact ⟨u,hu,hu',adjSym huv⟩
  exact avoidance_six hav hr hk hs (adjSym hxy) h1 h2 hbw
    (by grind) (by grind) (by simp [apart,verts]; grind)

theorem common_root (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hs : F.sum=6) (hp : cycleOn G (allV n) P) (hl : P.length=3)
    (hx : x ∉ P) (hy : y ∉ P) (hxy : adj G x y) (hw : 4≤card (outside (verts P)))
    (hall : ∀ x, x ∉ P → ∃ a, a ∈ P ∧ adj G x a) :
    ∃ a, a ∈ P ∧ ∀ z, z ∉ P → adj G z a := by
  have hne := adjNe hxy
  obtain ⟨a,ha,h1⟩ := hall x hx
  obtain ⟨b,hb,h2⟩ := hall y hy
  have hx' := removeOneCard (X:=outside (verts P)) hx
  have hy' := removeOneCard (show without (outside (verts P)) x y from ⟨hy,hne.symm⟩)
  obtain ⟨z,⟨hz,hzx⟩,hzy⟩ := cardPos (show 0<card (without (without (outside (verts P)) x) y) by omega)
  obtain ⟨d,hd,h3⟩ := hall z hz
  have hxa := same_root hav hr hk hs hp hl hx hy hz hzx hzy hxy ha hd h1 h3
  have hyb := same_root hav hr hk hs hp hl hy hx hz hzy hzx (adjSym hxy) hb hd h2 h3
  have hba : b=a := hyb.symm.trans hxa
  rw [hba] at h2
  refine ⟨a,ha,?_⟩
  intro u hu
  by_cases hux : u=x
  · exact hux.symm ▸ h1
  by_cases huy : u=y
  · exact huy.symm ▸ h2
  obtain ⟨v,hv,h4⟩ := hall u hu
  have := same_root hav hr hk hs hp hl hx hy hu hux huy hxy ha hv h1 h4
  rwa [←this]

theorem keep_pair (hr : rep c G) (e : Edge n) (ha : ∀ y, S y → adj G a y) (hs : 3≤card S) :
    ∃ u v, S u ∧ S v ∧ u≠v ∧ adj (swapIn c G e) a u ∧ adj (swapIn c G e) a v := by
  have h1 : ∀ U, inside U S → 2≤card U → ∃ u, U u ∧ adj (swapIn c G e) a u := by
    intro U hi hu
    apply keep_one hr e
    exact Nat.le_trans hu (cardMono (fun v hv => ⟨hv,ha v (hi v hv)⟩))
  obtain ⟨u,hu,hu'⟩ := h1 S (fun _ h => h) (by omega)
  obtain ⟨v,⟨hv,hv'⟩,ha'⟩ := h1 (without S u) (fun _ h => h.1) (by have := removeOneCard hu;omega)
  exact ⟨u,v,hu,hv,hv'.symm,hu',ha'⟩

theorem retain_disjoint (hr : rep c G) (hf : f ∈ edgeBetween x y) (hg : G f)
    (hcol : c f=c e) (h : adj G a b) (hd : a≠x) (hd' : a≠y) : adj (swapIn c G e) a b := by
  obtain ⟨g,hg',hh⟩ := h
  refine ⟨g,hg',Or.inr ⟨hh,?_⟩⟩
  intro h
  obtain rfl := repInject hr.1 hg hh (hcol.trans h.symm)
  exact ((pairEnds hf).2.2 a (pairEnds hg').1).elim hd hd'

theorem triangle_finish (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hs : F.sum=6) (hp : cycleOn G (allV n) P) (hl : P.length=3)
    (hx : x ∉ P) (hy : y ∉ P) (hxy : adj G x y) (hw : 4≤card (outside (verts P)))
    (ha : a∈P) (hall : ∀ z, z ∉ P → adj G z a) : False := by
  obtain ⟨b,d,hb,hd,hb',hd',hbd,_⟩ := after_first hp hl ha
  obtain ⟨f,hf,hg⟩ := hbd
  obtain ⟨e,he⟩ := getEdge (show d≠x by grind)
  have hde : adj (swapIn c G e) d x := ⟨e,he,Or.inl rfl⟩
  let Y := outside (verts P)
  have hx' := removeOneCard (X:=Y) hx
  have hne := adjNe hxy
  have hw' : 4 ≤ card Y := hw
  by_cases hcol : c f=c e
  · have hy' := removeOneCard (show without Y x y from ⟨hy,hne.symm⟩)
    obtain ⟨u,v,⟨⟨hu,hux⟩,huy⟩,⟨⟨hv,hvx⟩,hvy⟩,hne'⟩ :=
      twoIn (show 2≤card (without (without Y x) y) by omega)
    have hxy' := retain_disjoint hr hf hg hcol hxy (by grind) (by grind)
    have hu' := retain_disjoint hr hf hg hcol (adjSym (hall u hu)) hb'.symm hd'.symm
    have hv' := retain_disjoint hr hf hg hcol (adjSym (hall v hv)) hb'.symm hd'.symm
    change u ∉ P at hu
    change v ∉ P at hv
    exact avoidance_six hav (exchange hr e) hk hs hde hxy' (adjSym hu') hv'
      (by grind) hne' (by simp [apart,verts];grind)
  have hb'':adj (swapIn c G e) b d := ⟨f,hf,Or.inr ⟨hg,hcol⟩⟩
  obtain ⟨u,v,⟨hu,hux⟩,⟨hv,hvx⟩,hne',hu',hv'⟩ :=
    keep_pair hr e (S:=without Y x) (fun z hz => adjSym (hall z hz.1)) (by omega)
  change u ∉ P at hu
  change v ∉ P at hv
  exact avoidance_six hav (exchange hr e) hk hs hb'' hde (adjSym hu') hv'
    (by grind) hne' (by simp [apart,verts];grind)

/-- Proposition 3.1 at multiplicity two, for all admissible n. -/
theorem two_triples (hf : IsOddLinearForest F) (hs : F.sum=6) (hn : F.sum≤n) :
    antiRamsey n F = target F n := by
  by_cases h : F.sum=n
  · subst n; exact spanning hf
  have hk := triple_mem hf (by have := hf.1;omega)
  apply (exact_iff hf hn).2
  intro c he
  apply Classical.byContradiction
  intro hav
  obtain ⟨G,ho⟩ := optimal_exists c
  have hs' := cover_step ((repSize ho.repr).trans he)
  have hb : hubs F=1 := by have := hf.1;have := hf.pos;have := hf.order;omega
  rw [hb,cover,Nat.one_mul,show chooseTwo (1+1)=1 by decide] at hs'
  obtain ⟨P,hp⟩ := dense_cycle_exists (G:=G) (by omega) (by omega)
  have hl := two_triples_triangle hf (by omega) hs hav ho he hp
  have hw := cardOutside (verts P)
  rw [cardList hp.1.2.1] at hw
  obtain ⟨⟨x,y,hx,hy,hxy⟩,hall⟩ := two_triples_counts hf hs hav ho.repr he hp hl
  obtain ⟨a,ha,hall'⟩ := common_root hav ho.repr hk hs hp.1 hl hx hy hxy (by omega) hall
  exact triangle_finish hav ho.repr hk hs hp.1 hl hx hy hxy (by omega) ha hall'

theorem pair_with_triple (hf : IsOddLinearForest F) (hq : F.length=2) (hk : 3 ∈ F)
    (hn : F.sum≤n) : antiRamsey n F = target F n := by
  have := hf.2.order
  by_cases h : F.sum=6
  · exact two_triples hf h hn
  exact two_odd_with_triple hf hq hk (by omega) hn

end
end OddForest
