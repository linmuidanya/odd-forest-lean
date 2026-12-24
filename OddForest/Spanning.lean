import OddForest.Cut
import OddForest.Prefix

/-! The spanning host admits a uniform proof. It includes unions of triples. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n}


theorem clique_step (he : size G = forcing F n) :
    chooseTwo (F.sum-2)+2 ≤ size G := by
  unfold forcing target at he
  omega

theorem cover_step (he : size G = forcing F n) :
    cover (hubs F) n+2 ≤ size G := by
  unfold forcing target at he
  omega

theorem cycle_accounts (G : Graph n) (hp : cycleOn G (allV n) P) :
    size G + missing G (verts P) =
    chooseTwo P.length + countIn G (outside (verts P)) +
      size (bipart G (outside (verts P)) (verts P)) := by
  have h := cut_parts G (verts P)
  have h' := lost_identity G (verts P)
  rw [cardList hp.2.1] at h'
  omega

theorem spanning_length (hn : 6 ≤ n) (he : chooseTwo (n-2)+2 ≤ size G) :
    ∃ P, longestCycle G (allV n) P ∧ n ≤ P.length+3 := by
  have hm := twiceChoose (n-2)
  have ht := Nat.sub_add_cancel (by omega : 2 ≤ n)
  have h0 : n-1 < size G := by
    have := Nat.mul_le_mul_right (n-2) (by omega : 4 ≤ n-2)
    omega
  obtain ⟨P,hp⟩ := dense_cycle_exists h0 (by omega)
  refine ⟨P,hp,?_⟩
  apply Nat.le_of_not_gt
  intro h
  have hh := egCycle hp
  rw [cardAll,countAllEdges] at hh
  have h1 := Nat.sub_add_cancel (by omega : 1 ≤ n)
  have h4 := Nat.sub_add_cancel (by omega : 4 ≤ n)
  have heq : 2*(chooseTwo (n-2)+2) = (n-4)*(n-1)+6 := by grind
  have := Nat.mul_le_mul_right (n-1) (by omega : P.length ≤ n-4)
  omega

theorem spanning_last (hav : avoids c F) (ho : Optimal c G) (hn : F.sum=n)
    (he : UsesColors c=forcing F n) (hp : longestCycle G (allV n) P)
    (hk : P.length+2=n) (hl : 7 ≤ P.length) (hodd : n%2=1) : False := by
  have hw := cardOutside (verts P)
  have hlen := cardList hp.1.2.1
  rw [hlen] at hw
  have hw' : card (outside (verts P)) = 2 := by omega
  have hd := dense_obstruction (S:=verts P) hav ho.repr (by omega) he (by omega) (by omega)
  have hs := clique_step ((repSize ho.repr).trans he)
  rw [show F.sum-2=P.length by omega] at hs
  have h := cycle_accounts G hp.1
  obtain ⟨x,hx,hp',ht⟩ := spoke_max hp (by omega)
  rw [hw'] at ht
  have he' := exterior_edges hp.1 hav ho (by omega) (by omega) (by omega)
  have hx' : 2 ≤ valence G (verts P) x := by omega
  have h1 := active_pair_empty hav ho.repr hp.1 (by omega) hn hx (by omega)
  have h2 := one_row_loss hp (by omega) hx hx'
  omega

theorem spanning_penultimate (hf : IsOddLinearForest F) (hav : avoids c F)
    (ho : Optimal c G) (hn : F.sum=n) (he : UsesColors c=forcing F n)
    (hp : longestCycle G (allV n) P)
    (hk : P.length+3=n) (hl : 6 ≤ P.length) (hodd : n%2=1) : False := by
  have hw := cardOutside (verts P)
  rw [cardList hp.1.2.1] at hw
  have hw' : card (outside (verts P)) = 3 := by omega
  have hs := clique_step ((repSize ho.repr).trans he)
  rw [show F.sum-2=P.length+1 by omega,nextChoose] at hs
  have h := cycle_accounts G hp.1
  obtain ⟨x,hx,hp',ht⟩ := spoke_max hp (by omega)
  rw [hw'] at ht
  have he' := exterior_edges hp.1 hav ho (by omega) (by omega) (by omega)
  have hx' : 2 ≤ valence G (verts P) x := by omega
  have h2 := one_row_loss hp hl hx hx'
  have := hf.order
  have := hf.1
  have h3 := triple_mem hf (by omega)
  have := off_cycle_triples hav ho.repr h3 hp.1 (by omega)
  omega

/-- All spanning hosts, including the independent all-triples base. -/
theorem spanning (hf : IsOddLinearForest F) : antiRamsey F.sum F = target F F.sum := by
  have hq := hf.1
  have hsize := hf.2.order
  have hpar := hf.order
  by_cases h : F.length%2=0
  · exact evenPrefix hf (Nat.le_refl _) h (by omega)
  apply (exact_iff hf (Nat.le_refl _)).2
  intro c he
  apply Classical.byContradiction
  intro hav
  obtain ⟨G,ho⟩ := optimal_exists c
  obtain ⟨P,hp,hl⟩ := spanning_length (by omega) (clique_step ((repSize ho.repr).trans he))
  have := cycle_room hav ho (by omega) (Nat.le_refl _) hp.1
  by_cases hk : P.length+2=F.sum
  · exact spanning_last hav ho rfl he hp hk (by omega) (by omega)
  exact spanning_penultimate hf hav ho rfl he hp (by omega) (by omega) (by omega)

end
end OddForest
