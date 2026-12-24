import OddForest.Assemble

/-! # Anti-Ramsey numbers of odd linear forests

Duo-Lei Wang, Theorem 1.1 of the corrected private reading edition.
Path orders count vertices. Every forest below has at least two components.
The maximum avoiding palette is one less than the first forcing palette. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n}


/-- A minimal failure on at least five paths of order at least five is impossible. -/
theorem HardCase.impossible (h : HardCase F n) : False := by
  obtain ⟨_,_,_,_,_,_,hf⟩ := h.frame
  exact hf.impossible

/-- The matching upper bound for all admissible hosts. -/
theorem upper (hf : IsOddLinearForest F) (hn : F.sum≤n) :
    antiRamsey n F≤target F n := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨_,_,hh,_⟩ := reduce_to_five hf hn (Nat.ne_of_gt h)
  exact hh.impossible

/-- Theorem 1.1, with the maximum avoiding convention. -/
theorem classification (n : Nat) (F : List Nat) (hf : IsOddLinearForest F) (hn : F.sum≤n) :
    antiRamsey n F=target F n :=
  Nat.le_antisymm (upper hf hn) (lower hf hn)

theorem classification_spec : Classification := classification

/-- The same theorem with every forest hypothesis and both branches displayed. -/
theorem classification_explicit (n : Nat) (F : List Nat)
    (hq : 2≤F.length) (horders : ∀ k∈F,3≤k ∧ k%2=1) (hn : F.sum≤n) :
    let b := (F.sum-F.length)/2-1
    antiRamsey n F=max (chooseTwo (F.sum-2)) (b*n-chooseTwo (b+1))+1 :=
  classification n F ⟨hq,horders⟩ hn

/-- Attainability and forcing are statements about genuine host colorings. -/
theorem sharp (hf : IsOddLinearForest F) (hn : F.sum≤n) :
    (∃ c : Coloring n, UsesColors c=target F n ∧ ¬HasRainbowCopy c F) ∧
    (∀ c : Coloring n, forcing F n≤UsesColors c → HasRainbowCopy c F) := by
  refine ⟨attained hf hn,?_⟩
  intro c hc
  apply Classical.byContradiction
  intro h
  have he := arWitness (c:=c) (F:=F) h
  rw [classification n F hf hn] at he
  unfold forcing at hc
  omega

/-- Characterization of the maximum without relying on the implementation
of the bounded search defining `antiRamsey`. -/
theorem classification_maximum (n : Nat) (F : List Nat) (hq : 2≤F.length)
    (horders : ∀ k∈F,3≤k ∧ k%2=1) (hn : F.sum≤n) :
    let b := (F.sum-F.length)/2-1
    let M := max (chooseTwo (F.sum-2)) (b*n-chooseTwo (b+1))+1
    (∃ c : Coloring n, UsesColors c=M ∧ ¬HasRainbowCopy c F) ∧
    (∀ c : Coloring n, ¬HasRainbowCopy c F → UsesColors c≤M) := by
  refine ⟨attained ⟨hq,horders⟩ hn,?_⟩
  intro c hc
  have hh := arWitness (c:=c) (F:=F) hc
  rw [classification_explicit n F hq horders hn] at hh
  exact hh

theorem clique_interval (hf : IsOddLinearForest F) (hn : F.sum≤n)
    (he : n≤lastClique (hubs F) F.length) :
    antiRamsey n F=chooseTwo (F.sum-2)+1 :=
  (classification n F hf hn).trans (plateau_value hf hn he)

theorem tie_host (hf : IsOddLinearForest F) (hn : F.sum≤n)
    (he : n*(2*hubs F)=numerator (hubs F) F.length) :
    antiRamsey n F=chooseTwo (F.sum-2)+1 ∧ antiRamsey n F=cover (hubs F) n+1 := by
  have hs := hf.order
  have ht := (tie_iff (n:=n) (b:=hubs F) (by omega) F.length).mpr he
  rw [classification n F hf hn]
  unfold target
  rw [show F.sum-2=2*hubs F+F.length by omega,ht,Nat.max_self]
  exact ⟨rfl,rfl⟩

theorem linear_interval (hf : IsOddLinearForest F) (hn : F.sum≤n)
    (he : firstLinear (hubs F) F.length≤n) :
    antiRamsey n F=cover (hubs F) n+1 :=
  (classification n F hf hn).trans (linear_value hf hn he)

end
end OddForest
