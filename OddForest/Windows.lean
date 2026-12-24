import OddForest.Translate
import OddForest.SuccessorLoss
import OddForest.Local
import OddForest.Tilt
import OddForest.Fresh

/-! Local cycle and exterior incidence bounds for the triple induction. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n} {A B : VSet n}


theorem vertex_charge (G : Graph n) (hx : S x) :
    countIn G S=countIn G (without S x)+valence G S x := by
  have hset : (fun a => without S x a ∨ a=x)=S := by funext a;unfold without;grind
  have h := add_count G (S:=without S x) (x:=x) (fun hy => hy.2 rfl)
  rw [hset] at h
  have he : valence G (without S x) x=valence G S x := by
    apply congrArg card
    funext v
    apply propext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(adjNe h.2).symm⟩,h.2⟩⟩
  rwa [he] at h

theorem valence_add (G : Graph n) (h : inside A B) (x : Fin n) :
    valence G B x = valence G A x + valence G (diff B A) x := by
  have he : diff (contacts G B x) (contacts G A x)=contacts G (diff B A) x := by
    funext v;unfold diff contacts;grind
  have hx : inside (contacts G A x) (contacts G B x) := fun _ hv => ⟨h _ hv.1,hv.2⟩
  exact (card_diff hx).trans (by rw [he];rfl)

theorem valence_cover (G : Graph n) (S A : VSet n) (x : Fin n) :
    valence G S x ≤ valence G A x + card (diff S A) := by
  have h := valence_add G (A:=meet S A) (B:=S) (fun _ h => h.1) x
  rw [show diff S (meet S A) = diff S A by funext;unfold diff meet;grind] at h
  have := valence_mono G (S:=meet S A) (T:=A) (fun _ h => h.2) x
  have := valence_le G (diff S A) x
  omega

theorem edge_on (ha : adj G x y) (hx : S x) (hy : S y) :
    pathOn G S [x,y] :=
  pathPrepend (pathSingleton G hy) rfl ha hx (by simp [adjNe ha])

theorem adjacent_bound (hp : longestCycle G (allV n) P) (hx : x∉P) (hy : y∉P)
    (ha : adj G x y) :
    2*valence G (verts P) x+valence G (verts P) y≤P.length := by
  have h := hp.1.1
  exact (spacing_path hp (edge_on ha (S:=outside (verts P)) hx hy)
    (x:=x) (y:=y) rfl rfl (Nat.le_refl 2) (by omega) (by decide)).edge.1

theorem TopSpoke.base (ht : TopSpoke G P x) (hd : 2≤valence G (verts P) x) :
    P.length ≤ missing G (verts P)+3 := by
  let p := valence G (verts P) x
  have h₁ : 2*p ≤ P.length := ht.ends.spaced
  have h₂ : 2≤p := hd
  have h₃ : p*(P.length-p-1) ≤ 2*missing G (verts P) := ht.ends.basic hd
  by_cases hp : p=2
  · rw [hp] at h₃;omega
  have h₄ := Nat.sub_add_cancel (show 2≤p by omega)
  have h₅ := Nat.sub_add_cancel (show p≤P.length by omega)
  have h₆ := Nat.sub_add_cancel (show 1≤P.length-p by omega)
  have h₇ := Nat.sub_add_cancel (show 3≤P.length-p by omega)
  have h₈ : p*(P.length-p-1)+6 = 2*P.length+(p-2)*(P.length-p-3) := by grind
  omega

theorem TopSpoke.cut (ht : TopSpoke G P x) :
    size (bipart G (outside (verts P)) (verts P)) ≤
      card (outside (verts P)) * valence G (verts P) x :=
  cut_le G (fun _ h h' => h h') (ht.best P ht.longest.1 rfl)

theorem outside_order (hf : IsOddLinearForest F)
    (he : size G=forcing F n) (hp : cycleOn G (allV n) P) :
    card (outside (verts P))+P.length+hubs F ≤
      2*(F.sum-2)+(size G-chooseTwo (F.sum-2)-2) := by
  have h := hf.order
  have ht := scaled_order hf.pos hf.minHubs (by omega) (clique_step he) (cover_step he) hf.pos
  have hw := cardOutside (verts P)
  rw [cardList hp.2.1] at hw
  omega

end
end OddForest
