import OddForest.TripleCycle

/-! A spoke exchange at the last cycle, with the low-degree alternative. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {e : Edge n}


theorem keep_one (hr : rep c G) (e : Edge n) (hd : 2 ≤ valence G S x) :
    ∃ z, S z ∧ adj (swapIn c G e) x z := by
  obtain ⟨a,b,ha,hb,⟨f,hf,hf'⟩,⟨g,hg,hg'⟩,hab⟩ := twoAdj hd
  by_cases h : c f = c e
  · refine ⟨b,hb,g,hg,Or.inr ⟨hg',?_⟩⟩
    intro h'
    obtain rfl := repInject hr.1 hf' hg' (h.trans h'.symm)
    have := pairVertices hf
    have := pairVertices hg
    grind
  exact ⟨a,ha,f,hf,Or.inr ⟨hf',h⟩⟩

theorem valence_pos (hy : S y) (ha : adj G x y) : 0 < valence G S x := by
  let U : VSet n := fun z => S z ∧ adj G x z
  have := removeOneCard (show U y from ⟨hy,ha⟩)
  change 0 < card U
  omega

theorem last_all_active (hav : avoids c F) (ho : Optimal c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum)
    (hx : x∉P) (hd : 2≤valence G (verts P) x) (hy : y∉P) :
    0<valence G (verts P) y := by
  let U : VSet n := fun a => a ∈ P ∨ 0<valence G (verts P) a
  have hu : Closed G U := by
    intro a b ha hab
    by_cases hb : b ∈ P
    · exact Or.inl hb
    by_cases ha' : a ∈ P
    · exact Or.inr (valence_pos ha' (adjSym hab))
    exact False.elim (active_isolated hav ho.repr hp hl ha' (ha.resolve_left ha') hb hab)
  have hx' : U x := Or.inr (by omega)
  apply Classical.byContradiction
  intro hn
  have hy' : ¬U y := fun h => h.elim hy hn
  obtain ⟨e,he⟩ := pairExists (x:=x) (y:=y) (fun h => hy' (h ▸ hx'))
  have hm : e ∈ edgeBetween x y := by simp [he]
  have hcy := across_preserves ho hu hx' hy' hm hp
  obtain ⟨z,hz,ha⟩ := keep_one ho.repr e hd
  have hxy : adj (swapIn c G e) x y := ⟨e,hm,Or.inl rfl⟩
  exact active_isolated hav (exchange ho.repr e) hcy hl hx (valence_pos hz ha) hy hxy

theorem last_independent (hav : avoids c F) (ho : Optimal c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum)
    (hx : x∉P) (hd : 2≤valence G (verts P) x) :
    countIn G (outside (verts P))=0 := by
  have h : ∀ Q, pathOn G (outside (verts P)) Q → Q.length ≤ 1 := by
    intro Q hq
    apply Nat.le_of_not_gt;intro ht
    obtain ⟨e,hxy,he⟩ := indexAdj (i:=0) hq.2.2.2 hq.2.1
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
    have ha := hq.2.2.1 _ (List.getElem_mem (l:=Q) (by omega : 0 < Q.length))
    have hb := hq.2.2.1 _ (List.getElem_mem (l:=Q) (by omega : 1 < Q.length))
    exact active_isolated hav ho.repr hp hl ha (last_all_active hav ho hp hl hx hd ha)
      hb ⟨e,hxy,he⟩
  have := egPathBound h
  omega

theorem removeIsolate (G : Graph n) (hx : S x) (h : ∀ y, S y → ¬adj G x y) :
    countIn G S = countIn G (without S x) := by
  have heq : (fun v => without S x v ∨ v=x)=S := by funext y;unfold without;grind
  have he := add_count G (S:=without S x) (x:=x) (fun h => h.2 rfl)
  have hv : valence G (without S x) x=0 := by
    apply Nat.eq_zero_of_not_pos;intro h'
    obtain ⟨y,hy,ha⟩ := cardPos (S:=fun y => without S x y ∧ adj G x y) h'
    exact h y hy.1 ha
  rw [heq,hv] at he
  exact he

theorem sparse_strict {S : VSet n}  (hd : apart S T)
    (hp : ∀ x, S x → valence G T x ≤ 1)
    (hi : ∀ x, S x → 0<valence G T x → ∀ y, S y → ¬adj G x y)
    (he : 0<countIn G S) (hc : ∀ X, inside X S → 0<countIn G X → countIn G X < card X) :
    size (bipart G S T)+countIn G S < card S := by
  by_cases h : ∃ x, S x ∧ 0<valence G T x
  · obtain ⟨x,hx,hx'⟩ := h
    have ht := sparse_strict (S:=without S x)
      (fun a ha => hd a ha.1) (fun a ha => hp a ha.1)
      (fun a ha hv y hy => hi a ha.1 hv y hy.1)
      (by rwa [← removeIsolate G hx (hi x hx hx')])
      (fun X hX => hc X (fun y hy => (hX y hy).1))
    have hval := hp x hx
    rw [fklvSplit G hd hx,removeIsolate G hx (hi x hx hx'),←removeOneCard hx]
    unfold valence at hval
    omega
  have h0 := cut_le G (k:=0) hd (by
    intro x hx
    exact Nat.le_of_not_gt (fun h' => h ⟨x,hx,h'⟩))
  have := hc S (fun _ h => h) he
  omega
termination_by card S
decreasing_by have := removeOneCard hx;omega

theorem sparse_alternative (hav : avoids c F) (ho : Optimal c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum) :
    countIn G (outside (verts P))=0 ∨
    size (bipart G (outside (verts P)) (verts P))+countIn G (outside (verts P)) <
      card (outside (verts P)) := by
  by_cases h0 : countIn G (outside (verts P))=0
  · exact Or.inl h0
  right
  let S := outside (verts P)
  have h1 : ∀ x, S x → valence G (verts P) x ≤ 1 := by
    intro x hx
    exact Nat.le_of_not_gt (fun h => h0 (last_independent hav ho hp hl hx h))
  have h2 : ∀ x, S x → 0<valence G (verts P) x → ∀ y, S y → ¬adj G x y :=
    fun _ hx hx' _ hy => active_isolated hav ho.repr hp hl hx hx' hy
  apply sparse_strict (S:=S) (T:=verts P) (fun _ h => h) h1 h2 (Nat.pos_of_ne_zero h0)
  intro X hX hx
  have hu : 0<card X := by
    have ht := countIn_bound G X
    apply Nat.pos_of_ne_zero;intro h;rw [h,show chooseTwo 0=0 by decide] at ht
    omega
  have hf := egCycleBound (G:=G) (S:=X) (k:=2) (by decide) hu
    (by
      intro Q hQ
      have ht := disjoint_cycles hav ho (by omega) hp
        (show cycleOn G (allV n) Q from ⟨hQ.1,hQ.2.1,fun _ _ => trivial,hQ.2.2.2⟩)
        (fun z hz => hX z (hQ.2.2.1 _ hz))
      omega)
  omega

theorem two_triples_triangle (hf : IsOddLinearForest F) (hn : F.sum<n) (hs : F.sum=6)
    (hav : avoids c F) (ho : Optimal c G) (he : UsesColors c=forcing F n)
    (hp : longestCycle G (allV n) P) : P.length=3 := by
  have hl := cycle_room hav ho (by omega) (by omega) hp.1
  have h3 := hp.1.1
  have hq := hf.1
  have hh := hf.order
  have := hf.pos
  have hk := triple_mem hf (by omega)
  have hb := cover_step ((repSize ho.repr).trans he)
  rw [show hubs F=1 by omega,cover,Nat.one_mul,show chooseTwo (1+1)=1 by decide] at hb
  apply Classical.byContradiction
  intro hn'
  have h4 : P.length=4 := by omega
  have ht := triple_cut hav ho.repr hk hp (by omega)
  have hw := cardOutside (verts P)
  have hlen := cardList hp.1.2.1
  rw [hlen] at hw
  have hd := dense_obstruction (S:=verts P) hav ho.repr (by omega) he (by omega) (by omega)
  have h := cycle_accounts G hp.1
  rw [h4,show chooseTwo 4=6 by decide] at h
  have := sparse_alternative hav ho hp.1 (by omega)
  omega

end
end OddForest
