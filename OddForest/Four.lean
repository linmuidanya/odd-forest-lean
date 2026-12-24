import OddForest.Seated
import OddForest.TripleInduction

/-! Reduction to a minimal failure with at least five components longer than three. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n}


structure HardCase (F : List Nat) (n : Nat) : Prop where
  odd : IsOddLinearForest F
  many : 5≤F.length
  long : 3∉F
  host : F.sum<n
  prev : ShorterClassified F n
  fails : antiRamsey n F≠target F n

theorem witness_spoke (hf : IsOddLinearForest F) (h3 : 3∉F) (hn : F.sum≤n)
    (hbad : antiRamsey n F≠target F n) :
    ∃ c : Coloring n, ∃ G P x, avoids c F ∧ Optimal c G ∧ UsesColors c=forcing F n ∧
      TopSpoke G P x := by
  have hb : 2≤hubs F := by have := hf.1;have := (long_lower hf h3).2;omega
  have h₀ : ¬(∀ c : Coloring n, UsesColors c=forcing F n → HasRainbowCopy c F) :=
    fun h => hbad ((exact_iff hf hn).mpr h)
  obtain ⟨c,hc⟩ := Classical.not_forall.mp h₀
  have he : UsesColors c=forcing F n := Classical.byContradiction
    (fun h => hc (fun e => False.elim (h e)))
  have hav : avoids c F := fun h => hc (fun _ => h)
  obtain ⟨G,ho⟩ := optimal_exists c
  obtain ⟨Q,hQ⟩ := cycle_exists hf hn ((repSize ho.repr).trans he) hb
  have := cycle_room hav ho (by have := hf.order;omega) hn hQ.1
  obtain ⟨P,x,ht,_⟩ := top_spoke_exists hQ (by omega)
  exact ⟨c,G,P,x,hav,ho,he,ht⟩

theorem minimal_long {F : List Nat} {n : Nat} (hf : IsOddLinearForest F) (h3 : 3∉F) (hn : F.sum≤n)
    (hbad : antiRamsey n F≠target F n) :
    ∃ R : List Nat, ∃ m, HardCase R m ∧ R.length≤F.length ∧ m≤n := by
  have hq : 3≤F.length := by
    have := hf.1
    apply Nat.le_of_not_gt
    intro h
    exact hbad (two_odd hf (by omega) hn)
  have hs : F.sum<n := by
    apply Nat.lt_of_le_of_ne hn
    intro h
    subst n
    exact hbad (spanning hf)
  by_cases hpre : ShorterClassified F n
  · have h₅ : 5≤F.length := by
      apply Nat.le_of_not_gt
      intro h₄
      obtain ⟨c,G,P,x,hav,ho,he,ht⟩ := witness_spoke hf h3 hn hbad
      obtain ⟨A,X,ha,hcut⟩ := small_dense hf hq (by omega) h3 hn hav ho he ht hpre
      exact hav (repCopy ho.repr (hcut.alternating hf ha))
    exact ⟨F,n,⟨hf,h₅,h3,hs,hpre,hbad⟩,Nat.le_refl _,Nat.le_refl _⟩
  apply Classical.byContradiction
  intro hneg
  apply hpre
  intro a R ha hp
  have hl := hp.length_eq
  rw [List.length_cons] at hl
  have ht : IsOddLinearForest R :=
    ⟨by omega,fun x hx => hf.2 _ (hp.mem_iff.mp (List.mem_cons_of_mem _ hx))⟩
  have hr : 3∉R := fun h => h3 (hp.mem_iff.mp (List.mem_cons_of_mem _ h))
  have hsum := hp.sum_nat
  rw [List.sum_cons] at hsum
  have hu : R.sum≤n-(2*a+1) := by omega
  apply Classical.byContradiction
  intro hbad'
  obtain ⟨D,m,hc,hd,hm⟩ := minimal_long ht hr hu hbad'
  exact hneg ⟨D,m,hc,by omega,by omega⟩
termination_by F.length
decreasing_by
  have hlen := hp.length_eq
  rw [List.length_cons] at hlen
  omega

theorem reduce_to_five (hf : IsOddLinearForest F) (hn : F.sum≤n)
    (hbad : antiRamsey n F≠target F n) :
    ∃ R : List Nat, ∃ m, HardCase R m ∧ R.length≤(longPart F).length ∧ m≤n := by
  obtain ⟨u,hu,_,h3,hs,hm,hneg⟩ := reduce_to_long hf hn hbad
  obtain ⟨D,m,hc,hd,hm'⟩ := minimal_long hu h3 (Nat.le_of_lt hs) hneg
  exact ⟨D,m,hc,hd,by omega⟩

theorem at_most_four_long (hf : IsOddLinearForest F) (hn : F.sum≤n)
    (hq : (longPart F).length≤4) : antiRamsey n F=target F n := by
  apply Classical.byContradiction
  intro hbad
  obtain ⟨_,_,hc,hr,_⟩ := reduce_to_five hf hn hbad
  have := hc.many
  omega

end
end OddForest
