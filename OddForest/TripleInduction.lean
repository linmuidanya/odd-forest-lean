import OddForest.TripleStep

/-! Strong induction on the actual components. This discharges the all-triples theorem directly, including every equality and transition host. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {q : Nat} {H : List Nat}


def longPart (F : List Nat) := F.filter (fun a => a != 3)

theorem longPart_self (hk : 3∉F) : longPart F=F := by
  apply List.filter_eq_self.mpr
  intro a ha
  have : a≠3 := by intro h;subst a;contradiction
  simp [this]


theorem erase_three (h : 3∈F) : longPart (F.erase 3) = longPart F := by
  induction F with
  | nil => contradiction
  | cons a F ih =>
    by_cases ha : a=3
    · subst a;simp [longPart]
    have hm := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
    simp [longPart,ha] at ih ⊢
    exact ih hm

/-- A failed classification at any host produces a failed classification of
the actual longer components at an admissible, nonspanning host. -/
theorem reduce_to_long {F : List Nat} {n : Nat} (hf : IsOddLinearForest F) (hn : F.sum≤n)
    (hbad : antiRamsey n F ≠ target F n) :
    ∃ m, IsOddLinearForest (longPart F) ∧ 3≤(longPart F).length ∧ 3∉longPart F ∧
      (longPart F).sum<m ∧ m≤n ∧
      antiRamsey m (longPart F) ≠ target (longPart F) m := by
  have hq : 3≤F.length := by
    have := hf.1
    exact Nat.le_of_not_gt (fun h => hbad (two_odd hf (by omega) hn))
  have hs : F.sum<n := by
    apply Nat.lt_of_le_of_ne hn
    intro h;subst n;exact hbad (spanning hf)
  by_cases hk : 3∈F
  · let H := F.erase 3
    have h : RemovedTriple F H := ⟨hf,hq,(List.perm_cons_erase hk).symm⟩
    obtain ⟨hh,_,hlen,_⟩ := h.smaller
    obtain ⟨h1,h4⟩ := h.admissible hs
    have hdrop : ∃ u, H.sum ≤ u ∧ u≤n ∧ antiRamsey u H ≠ target H u := by
      by_cases he : antiRamsey (n-1) H=target H (n-1)
      · exact ⟨n-4,h4,by omega,fun he' => hbad
          (h.step hs (Nat.le_of_eq he) (Nat.le_of_eq he'))⟩
      exact ⟨n-1,h1,by omega,he⟩
    obtain ⟨u,hu,hun,hbad'⟩ := hdrop
    obtain ⟨m,hf',hq',hk',hm,hmu,hbad''⟩ := reduce_to_long hh hu hbad'
    rw [←erase_three hk]
    exact ⟨m,hf',hq',hk',hm,Nat.le_trans hmu hun,hbad''⟩
  rw [longPart_self hk]
  exact ⟨n,hf,hq,hk,hs,Nat.le_refl _,hbad⟩
termination_by F.length
decreasing_by
  have he := (List.perm_cons_erase hk).length_eq
  rw [List.length_cons] at he
  omega

/-- All odd forests having at most two components longer than a triple. -/
theorem at_most_two_long (hf : IsOddLinearForest F) (hn : F.sum≤n)
    (h : (longPart F).length ≤ 2) : antiRamsey n F = target F n := by
  apply Classical.byContradiction;intro hbad
  obtain ⟨_,_,hq,_⟩ := reduce_to_long hf hn hbad
  omega

theorem triple_sum (q : Nat) : (List.replicate q 3).sum=3*q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [List.replicate_succ,List.sum_cons,ih];omega

/-- The all-triples classification in the maximum-avoiding convention.
The earlier companion's Proposition 3.1 is recovered here by the direct
deletion proof, without importing a small-k or large-host assertion. -/
theorem all_triples (hq : 2≤q) (hn : 3*q≤n) :
    antiRamsey n (List.replicate q 3) =
      max (chooseTwo (3*q-2)) (cover (q-1) n) + 1 := by
  have hf : IsOddLinearForest (List.replicate q 3) :=
    ⟨by simpa,fun k hk => by rw [(List.mem_replicate.mp hk).2];decide⟩
  have h0 : longPart (List.replicate q 3) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hk
    rw [(List.mem_replicate.mp ha).2] at hb
    contradiction
  have h := at_most_two_long hf (by rwa [triple_sum]) (by rw [h0];decide)
  rw [h,target,hubs,triple_sum,List.length_replicate,show (3*q-q)/2-1=q-1 by omega]

end
end OddForest
