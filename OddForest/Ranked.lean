import OddForest.HallBook

/-! An order of the hubs which alternates large and small pre-seed missing degrees. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H X U V : VSet n} {L D R : WalkList n} {x y z : Fin n} {a b ρ : Nat}


def rankIndex (i : Fin b) : Nat :=
  if i.val % 2=0 then i.val/2 else b-1-i.val/2

theorem rank_lt (i : Fin b) : rankIndex i<b := by
  unfold rankIndex
  split <;> omega

theorem rank_injective {i j : Fin b} (h : rankIndex i=rankIndex j) : i=j := by
  apply Fin.ext
  unfold rankIndex at h
  split at h <;> split at h <;> omega

theorem rank_sum {i j : Fin b} (h : i.val+1=j.val) :
    b≤rankIndex i+rankIndex j+1 := by
  unfold rankIndex
  split <;> split <;> omega

def alternateList (D : WalkList n) : WalkList n :=
  (List.finRange D.length).map (fun i => D[rankIndex i]'(rank_lt i))

theorem alternate_length (D : WalkList n) : (alternateList D).length=D.length := by
  simp [alternateList]

theorem alternate_simple (hd : D.Nodup) : (alternateList D).Nodup := by
  unfold alternateList List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (l:=List.finRange D.length)
    (fun h e => h (rank_injective ((List.Nodup.getElem_inj hd).mp e))) (List.nodup_finRange _)

theorem alternate_in (D : WalkList n) : inside (verts (alternateList D)) (verts D) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact List.getElem_mem _

def neighboring (D L : WalkList n) : Prop :=
  ∀ U x y V, L=U++x::y::V → D.length≤D.idxOf x+D.idxOf y+1

theorem neighboring.part (h : neighboring D L) {A B : WalkList n}
    (he : L=A++R++B) : neighboring D R := by
  intro U x y V hu
  apply h (A++U) x y (V++B)
  rw [he,hu];simp

theorem alternate_step (hd : D.Nodup) (i : Nat) (hi : i<(alternateList D).length) :
    D.idxOf ((alternateList D)[i])=rankIndex (⟨i,by rwa [alternate_length] at hi⟩ : Fin D.length) := by
  unfold alternateList at hi ⊢
  rw [List.getElem_map,hd.idxOf_getElem,List.getElem_finRange]
  rfl

theorem alternate_near (hd : D.Nodup) : neighboring D (alternateList D) := by
  intro U x y V he
  have h₁ : U.length<(alternateList D).length := by rw [he];simp
  have h₂ : U.length+1<(alternateList D).length := by rw [he];simp
  have ha := alternate_step hd U.length h₁
  have hb := alternate_step hd (U.length+1) h₂
  rw [show (alternateList D)[U.length]=x by simp only [he];rw [List.getElem_append_right (by omega)];simp] at ha
  rw [show (alternateList D)[U.length+1]=y by simp only [he];rw [List.getElem_append_right (by omega)];simp] at hb
  rw [ha,hb]
  exact rank_sum rfl

structure Ranked (G : Graph n) (H X : VSet n) (D : WalkList n) : Prop where
  simple : D.Nodup
  labels : verts D=H
  ordered : D.Pairwise (fun x y => width G X y≤width G X x)

theorem rankHubs (G : Graph n) (H X : VSet n) : ∃ D, Ranked G H X D := by
  let le := fun x y => decide (width G X y≤width G X x)
  have hp := List.mergeSort_perm (vertices H) le
  refine ⟨_,hp.nodup_iff.mpr (distinctVertices _),?_,?_⟩
  · funext v
    exact propext (hp.mem_iff.trans vertexMem)
  have he := List.pairwise_mergeSort (le:=le)
    (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) (vertices H)
  simpa [le] using he

theorem Ranked.length (h : Ranked G H X D) : D.length=card H := by
  rw [←h.labels,cardList h.simple]

def heavy (G : Graph n) (H X : VSet n) (ρ : Nat) := fun v => H v ∧ ρ≤width G X v

theorem Ranked.earlier (h : Ranked G H X D) (hx : H x) (hw : ρ≤width G X x) :
    D.idxOf x<card (heavy G H X ρ) := by
  have hm : x∈D := by rw [←h.labels] at hx;exact hx
  have hi := List.idxOf_lt_length_iff.mpr hm
  let U := D.take (D.idxOf x+1)
  have h₁ : inside (verts U) (heavy G H X ρ) := by
    intro v hv
    obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp hv
    unfold U at hi' ⊢
    rw [List.getElem_take]
    have hh : i<D.length := by rw [List.length_take] at hi';omega
    have hx' : H D[i] := by rw [←h.labels]; exact List.getElem_mem _
    refine ⟨hx',?_⟩
    by_cases ha : i=D.idxOf x
    · subst i
      rwa [List.getElem_idxOf hi]
    rw [List.length_take] at hi'
    have hh' := List.pairwise_iff_getElem.mp h.ordered _ _ hh hi (by omega)
    rw [List.getElem_idxOf] at hh'
    omega
  have h₂ := cardMono h₁
  rw [cardList (h.simple.sublist (List.take_sublist _ _))] at h₂
  rw [List.length_take] at h₂
  omega


theorem Ranked.middle (h : Ranked G H X D) (ρ : Nat) :
    ∃ V : VSet n, card V≤2*card (heavy G H X ρ)-card H ∧
      ∀ x y, H x → H y → D.length≤D.idxOf x+D.idxOf y+1 →
        ρ≤width G X x → ρ≤width G X y → V x ∧ V y := by
  let a := card (heavy G H X ρ)
  let b := card H
  have hb : D.length=b := h.length
  have ha : a≤b := cardMono (fun _ h => h.1 : inside (heavy G H X ρ) H)
  let U := (D.take a).drop (b-a)
  refine ⟨verts U,?_,?_⟩
  · rw [cardList ((h.simple.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)),
      List.length_drop,List.length_take]
    change _≤2*a-b
    omega
  have hi (v : Fin n) (hv : H v) (h₁ : b≤D.idxOf v+a) (h₂ : D.idxOf v<a) : v∈U := by
    have he := List.idxOf_lt_length_iff.mpr (show v∈D by rw [←h.labels] at hv; exact hv)
    have ht : D.idxOf v-(b-a)<U.length := by
      unfold U
      rw [List.length_drop,List.length_take]
      omega
    refine List.mem_iff_getElem.mpr ⟨_,ht,?_⟩
    unfold U at ht ⊢
    rw [List.getElem_drop,List.getElem_take]
    simp only [show b-a+(D.idxOf v-(b-a))=D.idxOf v by omega]
    exact List.getElem_idxOf he
  intro x y hx hy hs h₁ h₂
  have h₃ : D.idxOf x<a := h.earlier hx h₁
  have h₄ : D.idxOf y<a := h.earlier hy h₂
  exact ⟨hi _ hx (by omega) h₃,hi _ hy (by omega) h₄⟩

end
end OddForest
