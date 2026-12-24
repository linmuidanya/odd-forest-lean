import OddForest.Budgets
import OddForest.Star

/-! The local degree consequences of charging one star or a star and its three ends. The smaller estimates are applied only at the smaller admissible hosts. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H : List Nat} {x y : Fin n}


def allowance (q : Nat) := (2*q-3)/3

theorem allowance_lower {q : Nat} (h : 3≤q) :
    (q-1)/2 ≤ allowance q ∧
    (q ≠ 4 → q/2 ≤ allowance q) ∧
    (5 ≤ q → 2 ≤ allowance q ∧ q ≤ 2*allowance q+1) := by
  unfold allowance
  omega

def low (F : List Nat) (G : Graph n) : VSet n :=
  fun x => deg G x ≤ hubs F + allowance F.length

structure LocalTriples (F : List Nat) (G : Graph n) : Prop where
  upper : ∀ x, deg G x < F.sum
  neighbors : ∀ x, valence G (low F G) x ≤ 2
  four : F.length = 4 →
    ∀ x, 2 < valence G (fun v => deg G v ≤ hubs F+2) x →
     (hubs F=3 ∨ hubs F=4) ∧ n=2*hubs F+11 ∧ deg G x+1 = F.sum ∧
     ∀ y, adj G x y → deg G y ≤ hubs F+2 → deg G y=hubs F+2

theorem RemovedTriple.constraints (h : RemovedTriple F H) (hn : F.sum<n)
    (hav : avoids c F) (hr : rainbow c G) (hs : size G=forcing F n)
    (h₁ : antiRamsey (n-1) H ≤ target H (n-1))
    (h₄ : antiRamsey (n-4) H ≤ target H (n-4)) : LocalTriples F G := by
  obtain ⟨u,v,e⟩ := h.budgets hn
  have hq := h.number
  have hu := triple_high_center h.perm hav hr (by omega)
  refine ⟨hu,?_,?_⟩
  · intro x
    have := hu x
    apply triple_low_neighbors h.perm hav hr
    unfold allowance
    omega
  intro h4 x hx
  have := hu x
  have hh : size G+2 < antiRamsey (n-4) H + deg G x + 3*(hubs F+2) :=
    Nat.lt_of_not_ge (fun h' => Nat.not_le_of_gt hx
      (triple_low_neighbors h.perm hav hr x _ h'))
  obtain ⟨h₀,hb⟩ := e (by omega)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro y ha hy
  apply Nat.le_antisymm hy
  apply Nat.le_of_not_gt
  intro h'
  exact (Nat.not_le_of_gt hx) (triple_neighbor_cost h.perm hav hr x _ y hy ha (by omega))

theorem LocalTriples.bound (h : LocalTriples F G) {x : Fin n}
    (hs : inside S (low F G)) : valence G S x ≤ 2 :=
  Nat.le_trans (valence_mono _ hs _) (h.neighbors x)

end
end OddForest
