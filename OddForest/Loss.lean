import OddForest.Counts

/-! A direct application of Kopylov to one exterior vertex and the
cycle. The parity-dependent loss avoids a longer successor estimate at
the spanning host. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {G : Graph n} {P : WalkList n} {x : Fin n}

theorem odd_second (c : Nat) (hc : 6 ≤ c) (ho : c % 2 = 1) :
    h (c+1) (c+1) ((c+1-1)/2) + c ≤ chooseTwo c + 5 := by
  let z := c/2
  have hz : 3 ≤ z := by unfold z;omega
  have he : c=2*z+1 := by unfold z;omega
  rw [Nat.add_sub_cancel]
  change h (c+1) (c+1) z + c ≤ _
  unfold h
  rw [show c+1-z=z+2 by omega,show c+1+z-(c+1)=z by omega]
  have h1 := twiceChoose c
  have h2 := twiceChoose (z+2)
  have h3 := Nat.sub_add_cancel (by omega : 2 ≤ z)
  have h4 := Nat.sub_add_cancel hz
  have key : 2*(chooseTwo (z+2)+z*z+c) + (z-2)*(z-3) = 2*(chooseTwo c+5) := by grind
  omega

theorem even_second (c : Nat) (hc : 6 ≤ c) (ho : c % 2 = 0) :
    h (c+1) (c+1) ((c+1-1)/2) + c ≤ chooseTwo c + 6 := by
  let z := c/2
  have hz : 3 ≤ z := by unfold z;omega
  have he : c=2*z := by unfold z;omega
  by_cases hs : z=3
  · rw [show c=6 by omega];decide
  rw [Nat.add_sub_cancel]
  change h (c+1) (c+1) z + c ≤ _
  unfold h
  rw [show c+1-z=z+1 by omega,show c+1+z-(c+1)=z by omega]
  have h1 := twiceChoose c
  have h2 := twiceChoose (z+1)
  have h3 := Nat.sub_add_cancel hz
  have h4 := Nat.sub_add_cancel (by omega : 4 ≤ z)
  have key : 2*(chooseTwo (z+1)+z*z+c) + (z-3)*(z-4) = 2*(chooseTwo c+6) := by grind
  omega

theorem one_row_loss (hp : longestCycle G (allV n) P)
    (hl : 6 ≤ P.length) (hx : x ∉ P) (hd : 2 ≤ valence G (verts P) x) :
    P.length + valence G (verts P) x + P.length%2 ≤ missing G (verts P) + 6 := by
  obtain ⟨a,b,ha,hb,ha',hb',hne⟩ := twoAdj hd
  let U : VSet n := fun v => verts P v ∨ v=x
  have hc : twoConnected G U := by
    have he := blockEar (cycleVertexTwoConnected hp.1) ha hb hne (adjSym ha') (adjSym hb')
      (pathSingleton G (S:=allV n) (x:=x) trivial) rfl rfl
      (by simpa [apart,verts] using hx)
    have hm : unionV (verts P) (verts [x]) = U := by funext; simp [U,unionV,verts]
    rwa [hm] at he
  have hu : card U = P.length+1 := by
    rw [show card U = card (verts P)+1 from adjoin_card (verts P) x hx,cardList hp.1.2.1]
  have hk := kopylovCycle hc (Nat.le_refl _) (by omega : 5 ≤ card U)
    (by
      intro Q hQ
      have hcap := hp.2 Q ⟨hQ.1,hQ.2.1,fun _ _ => trivial,hQ.2.2.2⟩
      omega)
  have hc' := lost_identity G (verts P)
  rw [cardList hp.1.2.1] at hc'
  have h1 := first_end (by omega : 4 ≤ P.length) (Nat.lt_succ_self P.length)
  rw [hu,show countIn G U=countIn G (verts P)+valence G (verts P) x from add_count G hx] at hk
  simp only [Nat.succ_eq_add_one, show P.length+1-P.length=1 by omega] at h1
  by_cases h : P.length%2=1
  · have := odd_second _ hl h
    omega
  have := even_second _ hl (by omega)
  omega

theorem exterior_edges (hp : cycleOn G (allV n) P)
    {F : List Nat} {c : Coloring n} (hav : avoids c F) (ho : Optimal c G)
    (hpos : 0 < F.sum) (hk : P.length + 3 ≥ F.sum)
    (hn : P.length < n) : countIn G (outside (verts P))+1 ≤ card (outside (verts P)) := by
  have hs := cardOutside (verts P)
  rw [cardList hp.2.1] at hs
  have h := egCycleBound (G:=G) (S:=outside (verts P)) (k:=2) (by decide) (by omega)
    (by
      intro Q hQ
      have ht := disjoint_cycles hav ho hpos hp
        (show cycleOn G (allV n) Q from ⟨hQ.1,hQ.2.1,fun _ _ => trivial,hQ.2.2.2⟩)
        (fun z hz => hQ.2.2.1 _ hz)
      omega)
  omega

end
end OddForest
