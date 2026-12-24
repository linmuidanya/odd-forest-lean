import OddForest.Sums

/-! Degree sums, missing pairs and the two counts on successor sets. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n} {A B I J : VSet n} {k p d : Nat}


def contacts (G : Graph n) (S : VSet n) (x : Fin n) : VSet n :=
  fun v => S v ∧ adj G x v
def quiet (G : Graph n) (I : VSet n) : Prop :=
  ∀ x, I x → ∀ y, I y → ¬adj G x y
def omitted (G : Graph n) (S : VSet n) (x : Fin n) : Nat :=
  card S - 1 - valence G S x

theorem valence_in (G : Graph n) (hx : S x) :
    valence G S x = degreeIn G S x := by
  unfold valence degreeIn deg
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨hy,e,he,hg⟩
    have := pairVertices he
    exact ⟨e,he,hg,by unfold endsIn;grind⟩
  rintro ⟨e,he,hg,h⟩
  exact ⟨by have := pairVertices he; unfold endsIn at h;grind, e,he,hg⟩

theorem valence_ub (G : Graph n) (hx : S x) :
    valence G S x < card S :=
  cardStrict (S:=contacts G S x) (fun _ h => h.1) hx (fun h => adjNe h.2 rfl)

theorem valence_le (G : Graph n) (S : VSet n) (x : Fin n) :
    valence G S x ≤ card S := cardMono (S:=contacts G S x) (fun _ h => h.1)

theorem omit_sum (G : Graph n) (hi : inside I S) :
    mass I (omitted G S)+mass I (valence G S)=card I*(card S-1) := by
  apply mass_complement
  intro x hx
  exact Nat.sub_add_cancel (by have := valence_ub G (hi _ hx); omega)

theorem omit_total (G : Graph n) (S : VSet n) : mass S (omitted G S) ≤ 2*missing G S := by
  have he : verts (vertices S) = S := by funext z;exact propext vertexMem
  have ht := CycleBound.degreeTotal (vertices S) G
  rw [he,permMass _ (distinctVertices _),he,mass_eq (f:=degreeIn G S)
    (g:=valence G S) (A:=S) (fun _ hx => (valence_in G hx).symm)] at ht
  have h1 := omit_sum G (S:=S) (I:=S) (fun _ hx => hx)
  have h2 := twiceChoose (card S)
  have h3 := lost_identity G S
  rw [Nat.mul_sub,Nat.mul_one] at h1
  omega

theorem omit_part (G : Graph n) (hi : inside I S) : mass I (omitted G S) ≤ 2*missing G S := by
  have h := omit_total G S
  rw [mass_diff _ hi] at h
  omega

theorem valence_quiet (_hi : inside I S) (hq : quiet G I) (hx : I x) :
    valence G S x ≤ card (diff S I) :=
  cardMono (S:=contacts G S x) (fun y h => ⟨h.1,fun hy => hq x hx y hy h.2⟩)

theorem mass_cut (G : Graph n) (hd : apart S T) :
    size (bipart G S T)=mass S (valence G T) := by
  have he : verts (vertices S)=S := by funext z;exact propext vertexMem
  have ht : apart (verts (vertices S)) T := by rw [he];exact hd
  have hh := count_cut_list G ht (distinctVertices _)
  rw [he] at hh
  exact hh

theorem split_pairs (G : Graph n) (hi : inside I S) :
    countIn G S = countIn G I + countIn G (diff S I) + size (bipart G I (diff S I)) := by
  let H : Graph n := fun e => induced G I e ∨ induced G (diff S I) e
  have he : size H = countIn G I + countIn G (diff S I) := by
    apply splitSize H (induced G I) (induced G (diff S I))
    · intro e; rfl
    intro e he hf
    exact hf.2.1.2 he.2.1
  rw [←he]
  apply splitSize
  · intro e
    have := hi e.val.1;have := hi e.val.2
    unfold H induced endsIn bipart diff
    grind
  intro e
  unfold H induced endsIn bipart diff
  grind

theorem independent_charge (hi : inside I S) (hq : quiet G I) :
    countIn G S = countIn G (diff S I) + mass I (valence G S) := by
  have hd : apart I (diff S I) := fun _ h h' => h'.2 h
  have hz : countIn G I=0 := by
    have h : edges (induced G I) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨he,ha,hb⟩ := (memEdges _).mp he
      exact hq _ ha _ hb (edgeAdj he)
    unfold countIn size;rw [h];rfl
  rw [split_pairs G hi,hz,Nat.zero_add,mass_cut G hd]
  congr 1
  apply mass_eq
  intro x hx
  apply Nat.le_antisymm
  · exact cardMono (S:=contacts G (diff S I) x) (fun _ h => ⟨h.1.1,h.2⟩)
  exact cardMono (S:=contacts G S x) (fun y h => ⟨⟨h.1,fun hy => hq x hx y hy h.2⟩,h.2⟩)

theorem independent_loss (hi : inside I S) (hq : quiet G I) (h : card I<card S) :
    card I*(card S-card I-1)+card I*card S+2*missing G (diff S I) =
      2*missing G S + 2*mass I (valence G S) := by
  have h0 := card_diff hi
  have h1 := twiceChoose (card S)
  have h2 := twiceChoose (card (diff S I))
  have h3 := lost_identity G (diff S I)
  have h4 := lost_identity G S
  have h5 := independent_charge hi hq
  have he : card S-card I-1+1=card (diff S I) := by omega
  grind

end
end OddForest
