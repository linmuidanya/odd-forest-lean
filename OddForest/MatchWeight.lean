import OddForest.Windows

/-! A degree budget for a matching outside a longest cycle. Each alternating exterior row of maximum allowed degree has its own neighbour with zero contacts. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n} {A B : VSet n} {f : Fin n → Nat} {p : Nat}


theorem mass_const (S : VSet n) (p : Nat) : mass S (fun _ => p) = card S * p := by
  have := mass_complement (A:=S) (f:=fun _ => p) (g:=fun _ => 0) (d:=p) (fun _ _ => rfl)
  have := mass_le (A:=S) (f:=fun _ => 0) (d:=0) (fun _ _ => Nat.le_refl _)
  simp only [Nat.mul_zero] at *
  omega

theorem mass_ge (h : ∀ x, S x → p ≤ f x) : card S * p ≤ mass S f :=
  (mass_const S p) ▸ mass_le_of (f:=fun _ => p) h

theorem cut_ge (G : Graph n) (hd : apart S T)
    (h : ∀ x, S x → p≤valence G T x) : card S*p ≤ size (bipart G S T) := by
  rw [mass_cut G hd]
  exact mass_ge h

theorem bounded_edges (h : ∀ x, S x → valence G S x≤p) :
    2*countIn G S ≤ card S*p := Nat.le_trans (degree_total G S) (mass_le h)

theorem covered_edges (hs : inside A S) (h : quiet G (diff S A))
    (hm : ∀ x, A x → valence G S x≤p) : countIn G S ≤ card A*p := by
  have he : countIn G (diff S A)=0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨x,y,hx,hy,ha⟩ := exterior_exists hp
    exact h x hx y hy ha
  have hc := split_pairs G hs
  rw [he,mass_cut G (show apart A (diff S A) from fun _ h h' => h'.2 h)] at hc
  have h' := degree_total G A
  have hd := mass_le hm
  rw [mass_add (f:=valence G S) (fun x _ => valence_add G hs x)] at hd
  omega

theorem matching_trade (hA : inside A S) (hB : inside B S) (hab : apart A B)
    (h : ∀ u, S u → valence G S u≤1)
    (hw : ∀ x, A x → ∃ y, B y ∧ adj G x y) : card A ≤ card B := by
  have hl := cut_ge G hab (p:=1) (fun x hx => by
    obtain ⟨y,hy,ha⟩ := hw x hx
    exact valence_pos hy ha)
  rw [bipartFlip] at hl
  have hu := cut_le G (X:=B) (Y:=A) (k:=1) (fun _ b a => hab _ a b)
    (fun x hx => Nat.le_trans (valence_mono G hA x) (h x (hB x hx)))
  omega

end
end OddForest
