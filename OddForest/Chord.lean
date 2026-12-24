import OddForest.Contact

/-! Deleting the low vertices first permits an alternating path whose internal links need not form a complete cut. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {A U : VSet n} {a b : Nat} {R : List Nat} {x y z : Fin n} {e : Edge n}


theorem arbitrary_drop (hA : card A=a) (hU : card U=a+1) (hh : apart U A)
    (hg : a≤b) (hd : ∀ v, U v → deg G v≤b) :
    size G≤countIn G (diff (outside U) A)+dropCost n b a := by
  have h₀ : inside U (allV n) := fun _ _ => trivial
  have h₁ : inside A (outside U) := fun _ hx hu => hh _ hu hx
  have hd' := mass_le (A:=U) (f:=valence G (allV n)) (d:=b) (fun x hx => by
    rw [valence_full]; exact hd _ hx)
  have h₂ := split_pairs G h₀
  have ht : diff (allV n) U=outside U := by funext v;simp [diff,allV,outside]
  rw [countAllEdges,mass_cut G (fun _ h h' => h'.2 h),ht] at h₂
  rw [mass_add (fun v _ => valence_add G h₀ v),ht,hU] at hd'
  have h₃ := degree_total G U
  have hf := split_pairs G h₁
  have hx := bipartMax G (X:=A) (Y:=diff (outside U) A) (fun _ h h' => h'.2 h)
  have hv := countIn_bound G A
  have hs := card_diff h₁
  have ho := cardOutside U
  rw [hA] at hs hx hv
  rw [hU] at ho
  have hc := cover_count (show a≤n by omega)
  have hcost : (a+1)*b+chooseTwo a+a*card (diff (outside U) A)=dropCost n b a := by
    unfold dropCost
    have := Nat.sub_add_cancel hg
    have := twiceChoose a
    have := twiceChoose (a+1)
    have := congrArg (fun v => a*v) (show n=a+1+(a+card (diff (outside U) A)) by omega)
    have := congrArg (fun v => (a+1)*v) (Nat.sub_add_cancel hg)
    grind only
  omega

def addChord (c : Coloring n) (G : Graph n) (e : Edge n) : Graph n :=
  fun f => f=e ∨ EvenForest.discard c G [c e] f

def merged (G : Graph n) (e : Edge n) : Graph n :=
  fun f => f=e ∨ G f

theorem chord_rainbow (hr : rainbow c G) (e : Edge n) : rainbow c (addChord c G e) := by
  apply mappedDistinct (edgeListNodup _)
  intro u hu v hv h
  rcases (memEdges _).mp hu with rfl|h₁ <;> rcases (memEdges _).mp hv with rfl|h₂
  · rfl
  · exact False.elim (h₂.2 (by simp [h]))
  · exact False.elim (h₁.2 (by simp [h]))
  exact repInject hr h₁.1 h₂.1 h

theorem merge_rainbow (hr : rainbow c G) (S : VSet n) (e : Edge n) :
    rainbow (collapsed c (merged G e) S) (induced G S) := by
  have hm (f : Edge n) (hf : induced G S f) (hp : collapsed c (merged G e) S f=0) :
      c e=c f := by
    unfold collapsed at hp
    split at hp
    · rename_i h
      obtain ⟨g,rfl|hg,hg',h⟩ := h
      · exact h
      exact False.elim (hg' ((repInject hr hf.1 hg h.symm) ▸ hf.2))
    omega
  apply mappedDistinct (edgeListNodup _)
  intro u hu v hv h
  have h₁ := (memEdges _).mp hu
  have h₂ := (memEdges _).mp hv
  apply repInject hr h₁.1 h₂.1
  by_cases hz : collapsed c (merged G e) S v=0
  · exact (hm u h₁ (h.trans hz)).symm.trans (hm v h₂ hz)
  unfold collapsed at h hz
  split at h <;> split at h <;> grind only

theorem chord_restore {k : Nat} (hp : pathOn (EvenForest.discard c G [c e]) (allV n) P)
    (h₁ : P.head?=some x) (h₂ : P.getLast?=some y) (he : e∈edgeBetween y x)
    (hk : P.length=k) (h3 : 3≤k) (hperm : (k::R).Perm F) (hav : avoids c F)
    (hr : rainbow c G) (hi : apart (verts P) S)
    (hs : antiRamsey (card S) R<countIn G S) : False := by
  obtain ⟨ps,hc,hn,hu⟩ := force_from_graph (merge_rainbow hr S e) (fun _ h => h.2) hs
  obtain ⟨hd,i,hcol⟩ := collapse_recover hn hc.2
  have hcycle : cycleOn (addChord c G e) (allV n) P :=
    kpClose ⟨hp.1,hp.2.1,hp.2.2.1,fun _ h => Or.inr (hp.2.2.2 _ h)⟩
      h₁ h₂ ⟨e,he,Or.inl rfl⟩ (by omega)
  have hring := chord_rainbow hr e
  have hq : ∃ Q, pathOn (addChord c G e) (allV n) Q ∧ P.Perm Q ∧
      ∀ f, pathGraph Q f → c f≠i := by
    by_cases hh : ∃ f,addChord c G e f ∧ c f=i
    · obtain ⟨f,hf,rfl⟩ := hh
      obtain ⟨Q,hQ,hπ,hf'⟩ := breakCycle hcycle f
      exact ⟨Q,hQ,hπ,fun g hg he' => hf' ((repInject hring (hQ.2.2.2 _ hg) hf he') ▸ hg)⟩
    exact ⟨P,(openCycle hcycle).1,.refl _,fun f hf he' => hh ⟨f,(openCycle hcycle).1.2.2.2 _ hf,he'⟩⟩
  obtain ⟨Q,hQ,hπ,hq⟩ := hq
  have hdis : apart (verts Q) S := fun _ hx => hi _ (hπ.mem_iff.mpr hx)
  apply hav
  apply rainbow_permute hperm
  rw [←hk,hπ.length_eq]
  apply prepend_rainbow hc hd hQ.2.1 (fun z hz hz' => hdis z hz (hu _ hz'))
  · apply mappedDistinct (pathDistinct hQ.2.1)
    exact fun _ h _ h' => repInject hring (hQ.2.2.2 _ h) (hQ.2.2.2 _ h')
  intro f hf
  apply hcol f ((hQ.2.2.2 _ hf).imp_right (fun h => h.1)) _ (hq f hf)
  exact fun h => hdis _ (pathEnds hf _ (.inl rfl)) h.1

end
end OddForest
