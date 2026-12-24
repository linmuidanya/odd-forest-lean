import OddForest.Silent

/-! Retaining at least one spare vertex after dropping the rows with at most half the available contacts. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q t r w L u e y d a z : Int}


private theorem shortBoundary (h : RowCount b q t r w L u e y d)
    (hh : (b=9 ∧ q=5 ∧ t=2 ∧ r=1) ∨ (b=11 ∧ q=6 ∧ t=4 ∧ r=2) ∨
      (b=9 ∧ q=5 ∧ t=4 ∧ r=2 ∧ b+t-r≤u)) :
    L+(q-t)+2<w := by
  have h₁ := h.cycle.clique
  have h₂ := h.cycle.linear
  have h₃ := h.charge
  have h₄ := h.short
  have h₅ := h.edge
  have h₆ := h.balance
  have h₇ := h.parity
  have h₈ := h.split
  rcases hh with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,_⟩ <;>
    unfold twinNear loss at h₃ <;> unfold needed at h₁ h₂ <;> unfold twiceSpare at h₂ <;> omega

theorem RowCount.retained (h : RowCount b q t r w L u e y d) : L+(q-t)+2<w := by
  apply Int.lt_of_not_ge
  intro hs
  have hq := h.many
  have hb := h.hubs
  have hr := h.start
  have hu := h.finish
  have ht := h.range
  rcases h.split with ⟨he,hbonus⟩|⟨hi,_⟩
  · have ha : q-t=0 ∨ q-t=q-t ∧ 2*e≤(q-t)*w := Or.inr ⟨rfl,he⟩
    have hm := h.reject hs ha h.short
    by_cases h₀ : 2*r<t
    · exact Int.not_lt_of_ge hm (occupiedInner hq hb hr h₀ ht)
    have h₁ : t=2*r := by omega
    by_cases hl : q=t+1
    · by_cases hw : w≤2*q
      · exact Int.not_lt_of_ge (h.left hs ha h.short hw) (occupiedClique hq hb hl h₁)
      by_cases hd : b≤2*q
      · have h₀ := hbonus hl hd h₁ (by omega)
        exact Int.not_lt_of_ge (h.reject hs ha h₀) (occupiedShort hq hb hl h₁)
      exact Int.not_lt_of_ge hm (occupiedLong hq (by omega) hl h₁)
    by_cases hd : 2*q≤b
    · exact Int.not_lt_of_ge hm (occupiedLarge hq hd (by omega) (by omega) h₁)
    by_cases hd' : 7≤q ∧ 4≤t
    · exact Int.not_lt_of_ge hm (occupiedDeep hd'.1 hb hd'.2 (by omega) h₁)
    by_cases hs' : 6≤q ∧ t=2
    · exact Int.not_lt_of_ge hm (occupiedSmall hs'.1 hb hs'.2 (by omega))
    exact Int.not_lt_of_ge hs (shortBoundary h (by omega))
  have ha : (0:Int)=0 ∨ 0=q-t ∧ 2*e≤(q-t)*w := Or.inl rfl
  have hm := h.reject hs ha hi
  by_cases h₀ : 2*r<t
  · exact Int.not_lt_of_ge hm (silentInner hq hb hr h₀ ht)
  have h₁ : t=2*r := by omega
  by_cases hl : q=t+1
  · by_cases hw : w≤2*q
    · exact Int.not_lt_of_ge (h.left hs ha hi hw) (silentClique hq hb hl h₁)
    by_cases hd : 2*q≤b
    · exact Int.not_lt_of_ge hm (silentLong hq hd hl h₁)
    by_cases hq' : 7≤q
    · exact Int.not_lt_of_ge hm (silentShort hq' hb hl h₁)
    exact Int.not_lt_of_ge hs (shortBoundary h (by omega))
  by_cases hd : 2*q≤b
  · exact Int.not_lt_of_ge hm (silentLarge hq hd (by omega) (by omega) h₁)
  by_cases hd' : 7≤q ∧ 4≤t
  · exact Int.not_lt_of_ge hm (silentDeep hd'.1 hb hd'.2 (by omega) h₁)
  by_cases hs' : 6≤q ∧ t=2
  · exact Int.not_lt_of_ge hm (silentSmall hs'.1 hb hs'.2 (by omega))
  exact Int.not_lt_of_ge hs (shortBoundary h (by omega))

theorem Frame.retained {x : Fin n} {l t : Nat} (h : Frame F c G P x l t) :
    F.sum+card (shortRows G P x)<n := by
  have := h.row_count.retained
  have := h.parameters
  have := h.gap
  have hc := cardOutside (verts P)
  rw [cardList h.spoke.longest.1.2.1] at hc
  omega

end
end OddForest
