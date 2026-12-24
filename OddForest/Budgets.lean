import OddForest.ShortBound

/-! Both predecessor hosts for a deleted triple. These inequalities do not assume that a smaller host is on either particular side of the crossover. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H : List Nat} {k b q S₀ : Nat}


theorem transition_bracket (hb : 2≤b) (hq : q≤b+1) (hk : k=2*b+q) :
    cover b (2*b+3*q-1) ≤ chooseTwo k ∧
    (cover b (2*b+3*q-1) = chooseTwo k → b=q ∨ b+1=q) ∧
    chooseTwo k ≤ cover b (2*k) := by
  have hn := numerator_eq b q
  have hu := branch_identity (show b≤2*k by omega) q
  have hl := branch_identity (show b≤2*b+3*q-1 by omega) q
  rw [←hk] at hu hl
  have h1 := Nat.sub_add_cancel (show 1≤2*b+3*q by omega)
  have h₁ : 2*chooseTwo k=2*cover b (2*b+3*q-1)+(b+1-q)*(b-q) := by
    by_cases h : q≤b
    · have := Nat.sub_add_cancel h;have := Nat.sub_add_cancel hq;grind
    have := Nat.sub_add_cancel hq
    rw [show b+1-q=0 by omega];grind
  have h₂ : chooseTwo k ≤ cover b (2*k) := by
    have hq' := Nat.mul_le_mul hq hq
    have he : 2*chooseTwo k+3*b*b+b+q = 2*cover b (2*k)+q*q := by grind
    have hz : (b+1)*(b+1)=b*b+2*b+1 := by grind
    have hbb := Nat.mul_le_mul_left b hb
    rw [Nat.mul_assoc 3 b b] at he
    omega
  refine ⟨by omega,?_,h₂⟩
  intro h
  by_cases h' : b≤q
  · omega
  have := Nat.mul_pos (show 0<b+1-q by omega) (show 0<b-q by omega)
  omega

theorem charge_tilt (hb : 2≤b) (hq : q≤b+1) (hk : k=2*b+q) (hn : k+2≤n)
    (hc : chooseTwo k+2≤S₀) (hl : cover b n+2≤S₀) :
    chooseTwo k+n+2 ≤ S₀+2*k ∧
    cover b n+(2*b+3*q-1)+2 ≤ S₀+n ∧
    (cover b n+(2*b+3*q-1)+2=S₀+n →
       n=2*b+3*q-1 ∧ (b=q ∨ b+1=q)) := by
  obtain ⟨hle,heq,hup⟩ := transition_bracket hb hq hk
  have hc' : chooseTwo k+n+2 ≤ S₀+2*k := by
    by_cases h : n≤2*k
    · omega
    have := cover_growth (show 2*k≤n by omega) (show b≤2*k by omega)
    have := Nat.mul_le_mul_right (n-2*k) hb
    omega
  refine ⟨hc',?_⟩
  by_cases hn' : n>2*b+3*q-1
  · omega
  have := cover_growth (show n≤2*b+3*q-1 by omega) (show b≤n by omega)
  have := Nat.mul_le_mul_right (2*b+3*q-1-n) hb
  exact ⟨by omega,fun _ => ⟨by omega,heq (by omega)⟩⟩

structure RemovedTriple (F H : List Nat) : Prop where
  forest : IsOddLinearForest F
  number : 3≤F.length
  perm : (3::H).Perm F

theorem RemovedTriple.smaller (h : RemovedTriple F H) :
    IsOddLinearForest H ∧ F.sum=H.sum+3 ∧ F.length=H.length+1 ∧ hubs F=hubs H+1 := by
  have hf := h.forest
  have hlen := h.perm.length_eq
  have hsum := h.perm.sum_nat
  rw [List.length_cons] at hlen
  rw [List.sum_cons] at hsum
  have := h.number
  have hh : IsOddLinearForest H := ⟨by omega,
    fun x hx => hf.2 x (h.perm.mem_iff.mp (List.mem_cons_of_mem _ hx))⟩
  have := hh.order
  have := hf.order
  exact ⟨hh,by omega,by omega,by omega⟩

theorem RemovedTriple.admissible (h : RemovedTriple F H) (hn : F.sum<n) :
    H.sum≤n-1 ∧ H.sum≤n-4 := by have := h.smaller;omega

theorem RemovedTriple.changes (h : RemovedTriple F H) (hn : F.sum<n) :
    chooseTwo (F.sum-2)+6=chooseTwo (H.sum-2)+3*(F.sum-2) ∧
    cover (hubs F) n+1=cover (hubs H) (n-1)+n ∧
    cover (hubs F) n+4=cover (hubs H) (n-4)+n+3*hubs F := by
  obtain ⟨hh,hs,_,hb⟩ := h.smaller
  have hs' := hh.order
  have h1 := cover_count (show hubs H ≤ n-1 by omega)
  have h2 := cover_count (show hubs H ≤ n-4 by omega)
  have h3 := cover_count (show hubs F ≤ n by omega)
  have h4 := nextChoose (hubs F)
  have hn1 := Nat.sub_add_cancel (show 1≤n by omega)
  have hn4 := Nat.sub_add_cancel (show 4≤n by omega)
  have hq := hh.1
  constructor
  · rw [show F.sum-2=H.sum-2+1+1+1 by omega,nextChoose,nextChoose,nextChoose]
    omega
  exact ⟨by grind,by grind⟩

/-- The one-center and four-vertex losses, including the equality locus.
In particular these comparisons also allow H to consist entirely of triples. -/
theorem RemovedTriple.budgets (h : RemovedTriple F H) (hn : F.sum<n) :
    target H (n-1)+n ≤ forcing F n ∧
    target H (n-4)+F.sum+3*hubs F+2*F.length ≤ forcing F n+6 ∧
    (target H (n-4)+F.sum+3*hubs F+2*F.length = forcing F n+6 →
      n=2*hubs F+3*F.length-1 ∧ (hubs F=F.length ∨ hubs F+1=F.length)) := by
  have ho := h.forest.order
  have hq := h.number
  have hm := h.forest.minHubs
  obtain ⟨hc,h₁,h₄⟩ := h.changes hn
  have hc' : chooseTwo (F.sum-2)+2 ≤ forcing F n := by unfold forcing target;omega
  have hl' : cover (hubs F) n+2 ≤ forcing F n := by unfold forcing target;omega
  obtain ⟨a,b,e⟩ := charge_tilt (by omega) hm (by omega) (by omega) hc' hl'
  unfold target
  exact ⟨by omega,by omega,fun eq => e (by omega)⟩

end
end OddForest
