import OddForest.Restore

/-! Deletion charges including the edges counted twice at the removed vertices. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {A B U : VSet n} {x y z : Fin n} {k b : Nat}


theorem valence_partition (G : Graph n) (S : VSet n) (x : Fin n) :
    deg G x=valence G S x+valence G (outside S) x := by
  have hd : apart (contacts G S x) (contacts G (outside S) x) :=
    fun _ h h' => h'.1 h.1
  have heu : unionV (contacts G S x) (contacts G (outside S) x) = neighbors G x := by
    funext y
    unfold contacts unionV outside neighbors
    grind
  exact (congrArg card heu.symm).trans (card_union hd)

theorem valence_full (G : Graph n) (x : Fin n) :
    valence G (allV n) x = deg G x := by
  unfold valence deg neighbors
  congr 1;funext; simp [allV]

theorem deg_limit (G : Graph n) (x : Fin n) : deg G x<n := by
  have := valence_ub G (show allV n x from trivial)
  rwa [cardAll,valence_full] at this

theorem valence_mono (G : Graph n) (hi : inside S T) (x : Fin n) :
    valence G S x ≤ valence G T x :=
  cardMono (S:=contacts G S x) (fun y h => ⟨hi y h.1,h.2⟩)

theorem mass_add {f g h : Fin n → Nat} {A : VSet n}
    (hfg : ∀ x, A x → f x=g x+h x) :
    mass A f=mass A g+mass A h := by
  by_cases hc : 0<card A
  · obtain ⟨x,hx⟩ := cardPos hc
    have ht := mass_add (A:=without A x) (fun y hy => hfg y hy.1)
    rw [mass_remove f hx,mass_remove g hx,mass_remove h hx,hfg x hx]
    omega
  have he : vertices A=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hc)
  simp [mass,he]
termination_by card A
decreasing_by have := removeOneCard hx;omega

theorem degree_total (G : Graph n) (S : VSet n) :
    2*countIn G S ≤ mass S (valence G S) := by
  have he : verts (vertices S)=S := by funext x;exact propext vertexMem
  have ht := CycleBound.degreeTotal (vertices S) G
  rw [he,permMass _ (distinctVertices _),he,mass_eq (f:=degreeIn G S)
    (g:=valence G S) (A:=S) (fun _ hx => (valence_in G hx).symm)] at ht
  exact ht

theorem deletion_charge (G : Graph n) (U : VSet n) :
    size G + countIn G U ≤ countIn G (outside U) + mass U (deg G) := by
  have hi := degree_total G U
  have hh := cut_parts G U
  rw [bipartFlip,mass_cut G (fun _ h h' => h' h)] at hh
  rw [mass_add (f:=deg G) (g:=valence G U) (h:=valence G (outside U))
    (fun x _ => valence_partition G U x)]
  omega

theorem triple_high_center {H : List Nat} (hperm : (3::H).Perm F) (hav : avoids c F)
    (hr : rainbow c G) (he : antiRamsey (n-1) H + n ≤ size G) (x : Fin n) :
    deg G x < F.sum := by
  have h0 := hperm.sum_nat
  rw [List.sum_cons] at h0
  have hs := egVertexDelete G (allV n) x
  rw [countAllEdges, degreeIn, inducedUniverse] at hs
  have hx := deg_limit G x
  have hcard := removeOneCard (X:=allV n) (x:=x) trivial
  rw [cardAll] at hcard
  apply Nat.lt_of_not_ge
  intro h
  apply triple_restore hperm hav hr (x:=x) (S:=without (allV n) x)
    (by rw [show card (without (allV n) x) = n-1 by omega];omega) (fun h => h.2 rfl)
  intro U _ hu
  have := valence_partition G U x
  have := valence_le G U x
  omega

theorem triple_neighbor_cost {H : List Nat} (hperm : (3::H).Perm F) (hav : avoids c F)
    (hr : rainbow c G) (x : Fin n) (B : Nat)
    (u : Fin n) (hu0 : deg G u ≤ B) (hu1 : adj G x u)
    (he : antiRamsey (n-4) H + deg G x + deg G u + 2*B ≤ size G + 2) :
    valence G (fun v => deg G v≤B) x ≤ 2 := by
  apply Nat.le_of_not_gt
  intro h
  let A := contacts G (fun v => deg G v≤B) x
  have hu : A u := ⟨hu0,hu1⟩
  obtain ⟨v,w,⟨hv,hvu⟩,⟨hw,hwu⟩,hvw⟩ := twoIn
    (show 2≤card (without A u) by have := removeOneCard hu; change 2<card A at h;omega)
  let L := verts [u,v,w]
  have hlen : card L=3 := cardList (p:=[u,v,w]) (by simp;grind)
  have hh : inside L A := by intro y hy;simp [L,verts] at hy;grind
  have hx : ¬L x := fun h => adjNe (hh x h).2 rfl
  let U : VSet n := fun y => L y ∨ y=x
  have hx' : U x := Or.inr rfl
  have hcount : card U=4 := (adjoin_card L x hx).trans (by omega)
  have hcut := cardOutside U
  have hsum : mass L (deg G)≤deg G u + 2*B := by
    have hu' : L u := by simp [L,verts]
    have hv' := removeOneCard hu'
    have hh' := mass_le (A:=without L u) (f:=deg G) (d:=B) (fun z hz => (hh z hz.1).1)
    rw [show card (without L u)=2 by omega] at hh'
    rw [mass_remove _ hu']
    omega
  have hremove : without U x = L := by funext z;unfold without U;grind
  have hu' := deletion_charge G U
  rw [mass_remove _ hx',hremove] at hu'
  have hdeg : valence G L x = 3 := Nat.le_antisymm (by rw [←hlen];exact valence_le _ _ _)
    (by rw [←hlen];exact cardMono (S:=L) (fun a ha => ⟨ha,(hh a ha).2⟩))
  have hid : countIn G U=countIn G L+3 := (add_count G hx).trans (by rw [hdeg])
  apply triple_restore hperm hav hr (x:=x) (S:=outside U)
    (by rw [show card (outside U)=n-4 by omega];omega) (fun h => h hx')
  intro X hi _
  rw [←hdeg]
  exact valence_mono G (fun z hz h => hi _ h (Or.inl hz)) x

theorem triple_low_neighbors {H : List Nat} (hperm : (3::H).Perm F) (hav : avoids c F)
    (hr : rainbow c G) (x : Fin n) (B : Nat)
    (he : antiRamsey (n-4) H + deg G x + 3*B ≤ size G + 2) :
    valence G (fun v => deg G v≤B) x ≤ 2 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨u,h0,h1⟩ := cardPos (S:=contacts G (fun v => deg G v≤B) x)
    (Nat.lt_trans (by decide : 0<2) h)
  exact Nat.not_le_of_gt h (triple_neighbor_cost hperm hav hr x B u h0 h1 (by omega))

end
end OddForest
