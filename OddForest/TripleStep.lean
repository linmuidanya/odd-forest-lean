import OddForest.HighStar
import OddForest.Pairs

/-! Removal of one actual P₃. The two genuine predecessors are sufficient, including when they consist entirely of triples. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x : Fin n} {l d : Nat} {H : List Nat}


theorem extra_steps (hd : 3 ≤ d) (hl : 3≤l) :
    chooseTwo d + 3*d + 2*l ≤ chooseTwo (d+l) + 3 := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : l=2
    · subst l
      rw [show d+(2+1)=d+1+1+1 by omega,nextChoose,nextChoose,nextChoose]
      omega
    rw [←Nat.add_assoc,nextChoose]
    have := ih (by omega)
    omega

theorem triple_long (hf : IsOddLinearForest F)
    (hav : avoids c F) (ho : Optimal c G) (he : size G=forcing F n) (hk : 3∈F)
    (hc : LocalTriples F G) (ht : TopSpoke G P x)
    (hl : P.length+l+2=F.sum) (hr : 2*hubs F+2≤P.length) (hd : 3≤l) : False := by
  have hp := ht.longest
  have hq := hf.order
  have hb := hf.minHubs
  let Y := outside (verts P)
  let A := highRows F G P
  let B := diff Y A
  let p := valence G (verts P) x
  have hi : inside A Y := fun _ h => h.1
  have hlow : inside B (low F G) := fun _ h => Classical.byContradiction (fun h' => h.2 ⟨h.1,h'⟩)
  have hm : card A≤1 := high_unique hf hav ho hk hc hp hl hr hd
  have hcut : size (bipart G Y (verts P)) ≤ 2*P.length + missing G (verts P) := by
    have h₁ := cut_le G (show apart (verts P) B from fun _ h h' => h'.1 h)
      (k:=2) (fun _ _ => hc.bound hlow)
    rw [cardList hp.1.2.1,bipartFlip,mass_cut G (show apart B (verts P)
      from fun _ h h' => h.1 h')] at h₁
    have h₂ := mass_le (A:=A) (f:=valence G (verts P)) (d:=p)
      (fun a ha => ht.best _ hp.1 rfl a ha.1)
    have h₃ : mass A (valence G (verts P)) ≤ missing G (verts P) := by
      by_cases h : 0<card A
      · obtain ⟨v,hv⟩ := cardPos h
        have h₄ := (high_extreme hf hav ho hc hp hl hr hd hv).2.2
        have h₅ : valence G (verts P) v≤p := ht.best _ hp.1 rfl v hv.1
        have h₆ : 2*p≤P.length := ht.ends.spaced
        have h₇ := ht.base (show 2≤p by omega)
        rw [show card A=1 by omega,Nat.one_mul] at h₂
        omega
      rw [show card A=0 by omega,Nat.zero_mul] at h₂
      omega
    rw [mass_cut G (show apart Y (verts P) from fun _ h h' => h h'),mass_diff _ hi]
    unfold B at h₁
    omega
  have hY : countIn G Y ≤ card Y+1 := by
    have hB := bounded_edges (G:=G) (S:=B) (p:=2) (fun _ _ => hc.bound hlow)
    have hA := mass_le (A:=A) (f:=valence G Y) (d:=2) (fun v hv =>
      Nat.le_of_eq (high_extreme hf hav ho hc hp hl hr hd hv).2.1)
    have hY' := touch_bound G hi
    have := card_diff hi
    unfold B at hB
    omega
  have h := cycle_accounts G hp.1
  have he' := clique_step he
  have hw := outside_order hf he hp.1
  have hs := extra_steps hp.1.1 hd
  rw [show P.length+l=F.sum-2 by omega] at hs
  unfold Y at hY hcut
  omega

theorem RemovedTriple.step (h : RemovedTriple F H) (hn : F.sum<n)
    (h₁ : antiRamsey (n-1) H ≤ target H (n-1))
    (h₄ : antiRamsey (n-4) H ≤ target H (n-4)) :
    antiRamsey n F = target F n := by
  have hf := h.forest
  have hq := h.number
  have hm := hf.minHubs
  have hb : 2 ≤ hubs F := by omega
  have hk : 3∈F := h.perm.mem_iff.mp (by simp)
  apply (exact_iff hf (by omega : F.sum ≤ n)).mpr
  intro c he
  apply Classical.byContradiction;intro hav
  obtain ⟨G,ho⟩ := optimal_exists c
  have hs := (repSize ho.repr).trans he
  have hc := h.constraints hn hav ho.repr.1 hs h₁ h₄
  obtain ⟨Q,hQ⟩ := cycle_exists hf (by omega) hs hb
  have := cycle_room hav ho (by have := hf.2.order;omega) (by omega) hQ.1
  obtain ⟨P,x,ht,hl⟩ := top_spoke_exists hQ (by omega)
  have hp := ht.longest
  have := triple_not_last hf hb (by omega) hav ho.repr he hk hp
  by_cases h₃ : P.length+3=F.sum
  · exact triple_at_one hf hq hav ho.repr hs hk hc ht h₃
  by_cases h₄ : P.length+4=F.sum
  · exact triple_at_two hf hq hav ho hs hk hc ht h₄
  have hr := triple_range hf hq hn hav ho hs hp
  exact triple_long hf hav ho hs hk hc ht (l:=F.sum-P.length-2) (by omega) (by omega) (by omega)

end
end OddForest
