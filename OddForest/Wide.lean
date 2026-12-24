import OddForest.SideData
import OddForest.Rigid

/-! A large nearly complete bipartite cut for the remaining three- and four-path configurations. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n} {A X U : VSet n} {l δ r e b : Nat}


def cutMiss (G : Graph n) (A X : VSet n) :=
  card X*card A-size (bipart G X A)

theorem cutMiss_eq (G : Graph n) (hd : apart X A) :
    cutMiss G A X+size (bipart G X A)=card X*card A :=
  Nat.sub_add_cancel (bipartMax G hd)

structure DenseCut (G : Graph n) (A X : VSet n) (t : Nat) : Prop where
  disjoint : apart X A
  order : t≤card X
  sparse : cutMiss G A X+1≤card X
  tight : card X≤t+1 → cutMiss G A X+2≤card X
  exactSize : card X=t → 2*cutMiss G A X<card X
  minimum : ∀ x, A x → 2≤valence G X x

theorem TopSpoke.contact_two (ht : TopSpoke G P x) (hy : contacts G (verts P) x y) :
    2≤valence G (peers G P x) y := by
  have hp := ht.longest
  have hl := hp.1.1
  let z := step P y (P.length-1)
  have hz : z∈P := step_mem hy.1 _
  have hs : step P z 1=y := by
    unfold z
    rw [step_add hp.1.2.1,show P.length-1+1=P.length by omega,step_round]
  have h₁ : peers G P x (step P y 1) :=
    ⟨step_mem hy.1 _,fun hh => nonconsecutive hp ht.external hy.1 hy.2 hh.2⟩
  have h₂ : peers G P x z := by
    refine ⟨hz,fun hh => ?_⟩
    have h' := nonconsecutive hp ht.external hz hh.2
    rw [hs] at h'
    exact h' hy.2
  have he := step_adj hp.1 hz
  rw [hs] at he
  apply Nat.le_of_not_gt
  intro hu
  exact step_distinct hp.1.2.1 hy.1 (i:=1) (j:=P.length-1) (by omega) (by omega)
    (one_contact (by omega) h₁ h₂ (step_adj hp.1 hy.1) (adjSym he))

theorem TopSpoke.dense_ledger (ht : TopSpoke G P x) (hp : valence G (verts P) x=b+1)
    (hk : P.length=2*(b+1)+δ) (hδ : δ≤1) (hs : Screen G P U l δ r e) :
    let A := contacts G (verts P) x
    let X := unionV (peers G P x) U
    apart X A ∧ card X=b+1+δ+card U ∧
    2*cutMiss G A X+P.length*(P.length-1)+2*mass U (valence G (verts P)) ≤
      2*missing G (verts P)+(b+1)*b+2*δ+2*(b+1)*card X := by
  intro A X
  let D := peers G P x
  have hi : inside A (verts P) := fun _ h => h.1
  have hiD : inside D (verts P) := fun _ h => h.1
  have hd : apart X A := fun v h h' => h.elim (fun hz => hz.2 h')
    (fun hz => hs.insideY _ hz h'.1)
  have hd' : apart D U := fun _ h h' => hs.insideY _ h' h.1
  have ha : card A=b+1 := hp
  have hv : card D=b+1+δ := by
    have := ht.peers_card
    unfold D;omega
  refine ⟨hd,?_,?_⟩
  · change card (unionV D U)=_
    rw [card_union hd',hv]
  have hm : mass U (valence G A)=mass U (valence G (verts P)) := by
    apply mass_eq
    intro v h
    apply Nat.le_antisymm (valence_mono G hi v)
    have hs' := hs.highU _ h
    have hv' := ht.confined (hs.insideY _ h) (by omega) (by omega)
    exact cardMono (S:=contacts G (verts P) v) (T:=contacts G A v)
      (fun _ hh => ⟨hv' _ hh,hh.2⟩)
  have hc := cutMiss_eq G hd
  rw [mass_cut G hd,mass_union _ hd',hm,ha,Nat.mul_comm (card X)] at hc
  have he := split_pairs G hi
  rw [bipartFlip,mass_cut G (fun _ h h' => h.2 h')] at he
  change countIn G (verts P) = countIn G A + countIn G D+mass D (valence G A) at he
  have h₁ := lost_identity G (verts P)
  rw [cardList ht.longest.1.2.1] at h₁
  have h₂ := ht.peers_edges (by omega)
  change countIn G D+_≤_ at h₂
  have h₃ := countIn_bound G A
  rw [ha] at h₃
  have h₄ := twiceChoose (b+1)
  have h₅ := twiceChoose P.length
  have h₆ : P.length*(P.length-1)+P.length=P.length*P.length := by
    rw [←Nat.mul_succ,show (P.length-1).succ=P.length by omega]
  grind


theorem small_dense (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (hq₄ : F.length≤4) (h3 : 3∉F) (hn : F.sum≤n) (hav : avoids c F)
    (ho : Optimal c G) (he : UsesColors c=forcing F n) (ht : TopSpoke G P x)
    (hpre : ShorterClassified F n) :
    ∃ A X, card A=hubs F+1 ∧ DenseCut G A X (hubs F+1+F.length) := by
  obtain ⟨hp,hk,hl⟩ := small_reduction hf hq hq₄ h3 hn hav ho he ht hpre
  have h₀ := hf.order
  have h₁ := (long_lower hf h3).2
  let δ := P.length-2*(hubs F+1)
  let l := F.sum-P.length-2
  have hδ : δ≤1 := by unfold δ;omega
  have hk' : P.length=2*(hubs F+1)+δ := by unfold δ;omega
  have hl' : P.length+l+2=F.sum := by unfold l;omega
  have h := rim_of hav ho ht.longest hl' (by omega) (by omega)
  obtain ⟨U,r,e,hs⟩ := h.screen (δ:=δ) (by omega) (by omega)
  have hd := hs.compare ht hf hq hq₄ h3 hn ((repSize ho.repr).trans he) hl'
    (by omega) rfl hp hk' hδ
  let A := contacts G (verts P) x
  let X := unionV (peers G P x) U
  obtain ⟨hdis,hc,hcost⟩ := ht.dense_ledger hp hk' hδ hs
  have hcost' := Int.ofNat_le.mpr hcost
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (by omega : 1≤P.length),
    Int.natCast_one,show ((2:Nat):Int)=2 by rfl] at hcost'
  obtain ⟨h2,h3,h4,h5⟩ := hd.capacity (m:=card X) (M:=cutMiss G A X)
    (by simpa [X] using congrArg (fun y : Nat => (y:Int)) hc) hcost'
  refine ⟨A,X,hp,hdis,by omega,by omega,by intro;have := h4 (by omega);omega,
    by intro;have := h5 (by omega);omega,?_⟩
  exact fun _ hv => Nat.le_trans (ht.contact_two hv) (valence_mono G (fun _ h => .inl h) _)

end
end OddForest
