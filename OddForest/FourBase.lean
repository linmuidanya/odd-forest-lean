import OddForest.MatchFinish

/-! Extremal estimate for excluding two disjoint triples and the small four-triple residual. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {A B : VSet n} {U V : WalkList n}


theorem all_triples_list (hf : OddOrders F) (he : F.sum=3*F.length) :
    F=List.replicate F.length 3 := by
  induction F with
  | nil => rfl
  | cons x F ih =>
    obtain ⟨⟨hx,_⟩,ho⟩ := OddOrders.cons.mp hf
    have hm := ho.order
    rw [List.length_cons,List.sum_cons] at he
    rw [List.length_cons,List.replicate_succ]
    exact congr (congrArg List.cons (by omega : x=3)) (ih ho (by omega))

theorem two_three (hp : pathOn G (allV n) P) (hl : P.length=6)
    (hu : pathOn G (outside (verts P)) U) (hv : pathOn G (outside (verts P)) V)
    (hs : U.length=3) (ht : V.length=3) (hd : apart (verts U) (verts V)) :
    copyIn G [3,3,3,3] := by
  obtain ⟨ps,he,hf,hg⟩ := cutPath [3,3] P (by simpa using hl)
  refine ⟨U::V::ps,⟨by simp [he,hs,ht],?_⟩,?_⟩
  · rw [List.flatten_cons,List.flatten_cons,hf,List.nodup_append,List.nodup_append]
    refine ⟨hu.2.1,⟨hv.2.1,hp.2.1,?_⟩,?_⟩
    · rintro x hx y hy rfl; exact hv.2.2.1 _ hx hy
    rintro x hx y hy rfl
    rcases List.mem_append.mp hy with hy|hy
    · exact hd _ hx hy
    exact hu.2.2.1 _ hx hy
  intro e h
  simp only [onEdges,List.flatMap_cons,List.mem_append] at h
  exact h.elim (hu.2.2.2 _) (fun h' => h'.elim (hv.2.2.2 _) (fun h'' => hp.2.2.2 _ (hg _ h'')))

theorem touch_bound (G : Graph n) (hi : inside A S) :
    countIn G S+countIn G A ≤ countIn G (diff S A)+mass A (valence G S) := by
  have hc := split_pairs G hi
  rw [mass_cut G (show apart A (diff S A) from fun _ h h' => h'.2 h)] at hc
  have h' := degree_total G A
  rw [mass_add (f:=valence G S) (fun x _ => valence_add G hi x)]
  omega

theorem no_two_three (hS : 7≤card S)
    (hd : ∀ U V, pathOn G S U → pathOn G S V → U.length=3 → V.length=3 →
      apart (verts U) (verts V) → False) :
    countIn G S+1<2*card S := by
  have hsmall (A : VSet n) (_hi : inside A S)
      (h : ∀ Q, pathOn G A Q → Q.length=3 → False) :
      2*countIn G A ≤ card A := by
    simpa using bounded_edges (G:=G) (S:=A) (p:=1) (by
      intro v hv
      apply Nat.le_of_not_gt;intro hv'
      obtain ⟨u,w,hu,hw,ha,hb,hne⟩ := twoAdj hv'
      exact h _ (three_out v u w hv hu hw (adjSym ha) hb hne) rfl)
  by_cases h : ∃ v, S v ∧ 5≤valence G S v
  · obtain ⟨v,hv,hdv⟩ := h
    have h1 : 2*countIn G (without S v) ≤ card (without S v) := by
      apply hsmall _ (fun _ h => h.1)
      intro Q hQ hlen
      have hvc := valence_cover G S (diff S (verts Q)) v
      have hsub : inside (diff S (diff S (verts Q))) (verts Q) := by
        intro x hx
        exact Classical.byContradiction (fun h => hx.2 ⟨hx.1,h⟩)
      have := cardMono hsub
      rw [cardList hQ.2.1] at this
      obtain ⟨a,b,ha,hb,ha',hb',hne⟩ :=
        twoAdj (G:=G) (x:=v) (S:=diff S (verts Q)) (by omega)
      have hv' : diff S (verts Q) v := ⟨hv,fun h => (hQ.2.2.1 v h).2 rfl⟩
      apply hd _ _ (three_out v a b hv ha.1 hb.1 (adjSym ha') hb' hne)
        (show pathOn G S Q from ⟨hQ.1,hQ.2.1,fun _ h => (hQ.2.2.1 _ h).1,hQ.2.2.2⟩) rfl hlen
      exact fun x hx => ((three_out v a b hv' ha hb (adjSym ha') hb' hne).2.2.1 _ hx).2
    have := valence_ub G hv
    have := vertex_charge G hv
    have := removeOneCard hv
    omega
  have hdeg : ∀ v, S v → valence G S v≤4 :=
    fun v hv => Nat.le_of_not_gt (fun h' => h ⟨v,hv,h'⟩)
  by_cases h' : ∃ v, S v ∧ 2≤valence G S v
  · obtain ⟨v,hv,hdv⟩ := h'
    obtain ⟨a,b,ha,hb,ha',hb',hne⟩ := twoAdj hdv
    let A := verts [a,v,b]
    have hQ := three_out v a b hv ha hb (adjSym ha') hb' hne
    have hi : inside A S := hQ.2.2.1
    have h3 : card A=3 := cardList hQ.2.1
    have h2 : 2≤countIn G A := by
      have h₁ := vertex_charge G (S:=A) (x:=v) (by simp [A,verts])
      have hh : inside (verts [a,b]) (contacts G A v) := by
        intro u hu
        simp [verts] at hu
        rcases hu with rfl|rfl <;> simp [contacts,A,verts] <;> assumption
      have hvd : 2≤valence G A v := by
        have := cardMono hh
        rw [cardList (p:=[a,b]) (by simp [hne])] at this
        exact this
      omega
    have h1 : 2*countIn G (diff S A)≤card (diff S A) := by
      apply hsmall _ (fun _ h => h.1)
      intro Q hQ' hlen
      exact hd _ _ hQ ⟨hQ'.1,hQ'.2.1,fun _ h => (hQ'.2.2.1 _ h).1,hQ'.2.2.2⟩ rfl hlen
        (fun x hx hx' => (hQ'.2.2.1 x hx').2 hx)
    have hm := mass_le (f:=valence G S) (A:=A) (d:=4) (fun x hx => hdeg x (hi x hx))
    have := touch_bound G hi
    have := card_diff hi
    omega
  have hm := bounded_edges (G:=G) (S:=S) (p:=1)
    (fun v hv => Nat.le_of_not_gt (fun h => h' ⟨v,hv,h⟩))
  omega

theorem block_attach_bound (hB : block G (allV n) S) :
    size (bipart G (outside S) S) ≤ card (outside S) := by
  have h : ∀ v, outside S v → valence G S v ≤ 1 := by
    intro v hv
    obtain ⟨B,hb,hbv⟩ := componentAt G hv
    obtain ⟨x,_,hx⟩ := oneAttachment hB hb
    apply Nat.le_of_not_gt;intro hd
    obtain ⟨y,z,hy,hz,hy',hz',hne⟩ := twoAdj hd
    exact hne ((hx y v hy hbv (adjSym hy')).trans (hx z v hz hbv (adjSym hz')).symm)
  simpa using cut_le G (show apart (outside S) S from fun _ h h' => h h') h

theorem four_min_cycle (hf : IsOddLinearForest F) (hq : F.length=4)
    (hb : hubs F=3) (hn : F.sum<n) (hav : avoids c F) (ho : Optimal c G)
    (he : size G=forcing F n) (hp : longestCycle G (allV n) P) : 8≤P.length := by
  have hh := hf.order
  have hs : F.sum=12 := by omega
  have hL := cover_step he
  have hC := clique_step he
  rw [hb,cover,show chooseTwo (3+1)=6 by decide] at hL
  rw [hs,show chooseTwo (12-2)=45 by decide] at hC
  have h₀ : 6≤P.length := by
    apply Nat.le_of_not_gt;intro h
    have ht := egCycle hp
    rw [cardAll,countAllEdges] at ht
    have := Nat.mul_le_mul_right (n-1) (show P.length ≤ 5 by omega)
    omega
  apply Nat.le_of_not_gt;intro h₁
  obtain ⟨B,hB⟩ := cycleBlockExists hp
  have hv := cardLe B
  have hB' := cardMono hB.2.2
  rw [cardList hp.1.2.1] at hB'
  have hc := block_budget hav ho (by omega) hB
  by_cases heq : card B=P.length
  · have hu := countIn_bound G B
    have hlen : P.length=6 := by
      apply Classical.byContradiction
      intro hne
      rw [heq,show P.length=7 by omega,show chooseTwo 7=21 by decide] at hu
      rw [heq,hs,show P.length=7 by omega] at hc
      omega
    have hBE : B=verts P := by
      funext v
      apply propext
      refine ⟨fun h => Classical.byContradiction (fun h' => ?_),hB.2.2 v⟩
      have := cardStrict hB.2.2 h h'
      rw [cardList hp.1.2.1] at this
      omega
    have htr := all_triples_list hf.2 (by omega)
    rw [hq] at htr
    have hx := block_attach_bound hB.2.1
    have hw := cardOutside B
    have hm := cut_parts G B
    have hy : countIn G (outside B)+1 < 2*card (outside B) := by
      apply no_two_three (by omega)
      rw [hBE]
      intro U V hU hV hl ht hd
      have hcopy := two_three (openCycle hp.1).1 hlen hU hV hl ht hd
      apply hav;apply repCopy ho.repr
      rw [htr]
      exact hcopy
    rw [heq,hlen,show chooseTwo 6=15 by decide] at hu
    omega
  have hK := kopylovCycle hB.2.1.2.1 (by omega : P.length+1 ≤ card B) (by omega)
    (show circBelow G B (P.length+1) from fun Q hQ =>
      Nat.lt_succ_of_le (hp.2 Q ⟨hQ.1,hQ.2.1,fun _ _ => trivial,hQ.2.2.2⟩))
  rcases (by omega : P.length=6 ∨ P.length=7) with h|h
  · rw [h,show (6+1-1)/2=3 by decide] at hK
    unfold EvenForest.h at hK
    rw [show chooseTwo (6+1-2)=10 by decide,show chooseTwo (6+1-3)=6 by decide] at hK
    rw [hs,h] at hc
    omega
  rw [h,show (7+1-1)/2=3 by decide] at hK
  unfold EvenForest.h at hK
  rw [show chooseTwo (7+1-2)=15 by decide,show chooseTwo (7+1-3)=10 by decide] at hK
  rw [hs,h] at hc
  omega

theorem triple_range (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (hn : F.sum<n) (hav : avoids c F) (ho : Optimal c G)
    (he : size G=forcing F n) (hp : longestCycle G (allV n) P) :
    2*hubs F+2 ≤ P.length ∨ F.sum≤P.length+4 := by
  by_cases h : F.length≤hubs F ∨ 4≤hubs F
  · exact Or.inl (cycle_range hf (by omega) h hav ho he hp).1
  have := hf.minHubs
  have := hf.order
  by_cases h' : F.length=4
  · have := four_min_cycle hf h' (by omega) hn hav ho he hp
    omega
  have hL := cover_step he
  rw [show hubs F=2 by omega,cover,show chooseTwo (2+1)=3 by decide] at hL
  have ht := egCycle hp
  rw [countAllEdges,cardAll] at ht
  by_cases hp : 5 ≤ P.length
  · omega
  have := Nat.mul_le_mul_right (n-1) (show P.length ≤ 4 by omega)
  omega

end
end OddForest
