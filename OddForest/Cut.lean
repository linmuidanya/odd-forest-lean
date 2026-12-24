import OddForest.Loss

/-! Removing a component by splitting a path into the remaining components. The two paths may be taken in any disjoint sets. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {k : Nat}


theorem two_pieces (hk : k ∈ F) (hp : pathOn G S P) (hq : pathOn G T Q)
    (hd : apart (verts P) (verts Q)) (hl : P.length = k) (hs : Q.length+k=F.sum) :
    copyIn G F := by
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hk
  apply permCopy List.perm_middle.symm
  have he : Q.length=(U++V).sum := by simp only [List.sum_append,List.sum_cons] at hs ⊢;omega
  obtain ⟨ps,hL,hf,he'⟩ := cutPath (U++V) Q he
  refine ⟨P::ps,⟨?_,?_⟩,?_⟩
  · simp only [List.map_cons,hl,hL]
  · rw [List.flatten_cons,hf,List.nodup_append]
    exact ⟨hp.2.1,hq.2.1,fun x hx y hy he => hd x hx (he.symm ▸ hy)⟩
  · intro e he
    rw [onEdges,List.flatMap_cons,List.mem_append] at he
    exact he.elim (hp.2.2.2 e) (fun h => hq.2.2.2 e (he' e h))

theorem outside_bound (hav : avoids c F) (hr : rep c G) (hk : k ∈ F) (hk' : 0<k)
    (hp : cycleOn G (allV n) P) (hl : P.length+k=F.sum) :
    2*countIn G (outside (verts P)) + card (outside (verts P)) ≤
      (k-1)*card (outside (verts P)) := by
  apply egPathBound
  intro Q hQ
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨A,ha,ha'⟩ := pathLengthDown hQ hk' (by omega)
  exact hav (repCopy hr (two_pieces hk ha (openCycle hp).1 (fun x hx => ha.2.2.1 x hx) ha' hl))

theorem off_cycle_triples (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : cycleOn G (allV n) P) (hl : P.length+3=F.sum) :
    2*countIn G (outside (verts P)) ≤ card (outside (verts P)) := by
  have := outside_bound hav hr hk (by decide) hp hl
  omega

theorem only_triples (h : OddOrders F) (he : F.sum=3*F.length) :
    ∀ k ∈ F, k=3 := by
  induction F with
  | nil => simp
  | cons k F ih =>
    obtain ⟨ha,hb⟩ := OddOrders.cons.mp h
    have := hb.order
    rw [List.sum_cons,List.length_cons] at he
    simp only [List.mem_cons]
    rintro x (rfl|hx)
    · omega
    · exact ih hb (by omega) x hx

theorem triple_mem (hf : IsOddLinearForest F) (ht : F.sum ≤ 3*F.length) : 3 ∈ F := by
  have := hf.2.order
  have := hf.1
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil F (by intro h; subst F; simp_all)
  exact only_triples hf.2 (by omega) k hk ▸ hk

theorem active_isolated (hav : avoids c F) (hr : rep c G) (hp : cycleOn G (allV n) P)
    (hk : P.length+2=F.sum) {x : Fin n} (hx : x ∉ P) (hx' : 0<valence G (verts P) x)
    {y : Fin n} (hy : y ∉ P) : ¬ adj G x y := by
  intro ha
  obtain ⟨z,hz,he⟩ := cardPos (S:=fun z => verts P z ∧ adj G x z) hx'
  obtain ⟨Q,hQ,hq⟩ := attachTwice hp hy hx hz (adjSym ha) he
  have := path_short hav hr (by omega) hQ
  omega

theorem active_pair_empty (hav : avoids c F) (hr : rep c G) (hp : cycleOn G (allV n) P)
    (hk : P.length+2=F.sum) (hn : F.sum=n) {x : Fin n}
    (hx : x ∉ P) (hx' : 0<valence G (verts P) x) : countIn G (outside (verts P))=0 := by
  let S := outside (verts P)
  let X := without S x
  have hx0 : S x := hx
  have hw := cardOutside (verts P)
  rw [cardList hp.2.1] at hw
  have hd : card X = 1 := by have := removeOneCard hx0; unfold X; unfold S at *; omega
  have h : valence G X x=0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨y,hy,ha⟩ := cardPos (S:=fun y => X y ∧ adj G x y) h
    exact active_isolated hav hr hp hk hx hx' hy.1 ha
  have heq : (fun y => X y ∨ y=x)=S := by funext y;unfold X without;grind
  have he := add_count G (S:=X) (x:=x) (fun h => h.2 rfl)
  rw [heq,h] at he
  have hg := countIn_bound G X
  rw [hd,show chooseTwo 1=0 by decide] at hg
  change countIn G S=0
  omega

end
end OddForest
