import OddForest.Retained

/-! Minimum induced exterior and the single vertex exchange of Section 5. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {B O H X K : VSet n} {x y z : Fin n} {b l t : Nat}


theorem attainMin {α : Type} {a : α} {R : α → Prop} (ha : R a) (f : α → Nat) :
    ∃ v, R v ∧ ∀ u, R u → f v ≤ f u := by
  by_cases h : ∀ u, R u → f a ≤ f u
  · exact ⟨_,ha,h⟩
  have : ∃ u, R u ∧ f u < f a := by
    apply Classical.byContradiction
    intro hn
    exact h fun u hu => Nat.le_of_not_lt fun ht => hn ⟨u,hu,ht⟩
  obtain ⟨u,hu,hlt⟩ := this
  exact attainMin hu f
termination_by f a

theorem excise_exact (G : Graph n) (hz : S z) :
    countIn G S=countIn G (without S z)+valence G S z := by
  have hn : ¬without S z z := fun h => h.2 rfl
  have h := add_count G hn
  rw [show (fun v => without S z v ∨ v=z)=S from by
    funext v
    simp only [without]
    by_cases hv : v=z <;> simp [hv,hz]] at h
  apply Nat.le_antisymm
  · rw [h]; exact Nat.add_le_add_left (valence_mono G (fun _ h => h.1 : inside (without S z) S) z) _
  rw [h]
  apply Nat.add_le_add_left
  apply cardMono
  exact fun v hv => ⟨⟨hv.1,(adjNe hv.2).symm⟩,hv.2⟩

structure Chosen (G : Graph n) (B O K : VSet n) : Prop where
  apartBO : apart B O
  sub : inside K B
  still : quiet G O
  least : ∀ U, inside U B → card U=card K →
    countIn G (unionV K O)≤countIn G (unionV U O)

theorem chooseCut (hd : apart B O) (ho : quiet G O) (hb : b ≤ card B) :
    ∃ K, Chosen G B O K ∧ card (diff B K)=b := by
  obtain ⟨U,hU,hu⟩ := take_card (U:=B) (a:=card B-b) (by omega)
  obtain ⟨K,⟨hK,hk⟩,hle⟩ := attainMin (R:=fun K => inside K B ∧ card K=card B-b)
    (a:=U) ⟨hU,hu⟩ (fun K => countIn G (unionV K O))
  exact ⟨K,⟨hd,hK,ho,fun U hi he => hle U ⟨hi,he.trans hk⟩⟩,by have := card_diff hK; omega⟩

theorem Chosen.swap (h : Chosen G B O K) (hx : diff B K x) (hz : K z) :
    valence G (unionV K O) z ≤ valence G (unionV K O) x := by
  let U := fun v => without K z v ∨ v=x
  have hi : inside U B := by
    rintro v (hv|rfl)
    · exact h.sub _ hv.1
    exact hx.1
  have hc : card U=card K := by
    have hu := removeOneCard (X:=U) (x:=x) (Or.inr rfl)
    have ht := removeOneCard hz
    rw [show without U x=without K z by
      funext v
      unfold U without
      by_cases hv : v=x <;> simp [hv,hx.2]] at hu
    omega
  have hm := h.least U hi hc
  have h₁ : ¬without (unionV K O) z x :=
    fun e => e.1.elim hx.2 (h.apartBO x hx.1)
  have he := add_count G h₁
  have heq : unionV U O = (fun v => without (unionV K O) z v ∨ v=x) := by
    funext v
    unfold U without unionV
    by_cases hv : v=z
    · simp [hv,h.apartBO _ (h.sub _ hz)]
    grind
  rw [heq,he,excise_exact G (S:=unionV K O) (z:=z) (Or.inl hz)] at hm
  have := valence_mono G (fun _ h => h.1 : inside (without (unionV K O) z) (unionV K O)) x
  omega

theorem Chosen.exchange (h : Chosen G B O K) (hx : diff B K x) :
    countIn G (unionV K O) ≤ card K * valence G (unionV K O) x := by
  apply covered_edges (fun _ hz => Or.inl hz : inside K (unionV K O)) _ (fun _ hz => h.swap hx hz)
  exact fun u hu v hv => h.still u (hu.1.resolve_left hu.2) v (hv.1.resolve_left hv.2)

end
end OddForest
