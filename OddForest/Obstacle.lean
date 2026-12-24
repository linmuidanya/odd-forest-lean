import OddForest.Recruit

/-! A Hall obstruction tested on all exterior vertices as well as the retained exterior. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H X U V : VSet n} {L D R : WalkList n} {x y z : Fin n} {a b ρ : Nat} {slots blocks : List (WalkList n)} {q : Nat} {f : Fin n → Nat} {I : VSet slots.length} {i : Fin slots.length} {Z : Nat} {t r L₀ β ψ C : Int}


structure Obstacle (b q t r m L β ψ j : Int) : Prop extends BadSize b q t r m L β ψ j where
  extra : t-r≤j →
    burden b q j*(m-j+1)+(j+2-(t-r))*(t-2*r)+4+β+
      (burden b q j-2*q+2*r)*L ≤ (t-r)*(2*m+5-(t-r))

theorem Recruits.block (h : Recruits G H X S q Z t r β ψ C)
    (hp : Positions H D q slots) (hk : Ranked G H X D)
    (hu : inside U X) (hc : card U+3=card X) (hb : Blocked G (unionV U S) slots I V) :
    Obstacle (card H) q t r ((card X:Int)-3) (card S) β ψ (card I) := by
  have hd : apart U S := fun v hv hw => h.split v hw (.inr (hu v hv))
  have hn := hb.many
  rw [card_union hd] at hn
  have hV : inside (diff V S) U := fun v hv => (hb.part v hv.1).resolve_right hv.2
  have hS : inside (meet V S) S := fun _ hv => hv.2
  have h₁ := card_meet V S
  have h₂ := cardMono hS
  have hv : Blocked G U slots I (diff V S) :=
    ⟨hb.pos,hV,by omega,fun i hi y hy => hb.clash i hi y hy.1⟩
  refine ⟨h.toBank.bad hp hk hu hc hv,?_⟩
  intro hz
  let p := max (card I) (2*(card I+q-card H))
  let a := card U+1-card I
  have hw (w : Fin n) (h' : V w) : p≤2*width G H w := by
    have hi := hb.weight hp.basic h'
    have hj := hp.more hb h'
    unfold p;omega
  have h₃ := h.count
  have hm := h.room
  have ht := cardOutside I
  have he := hp.number
  have ha : (a:Int)=((card X:Int)-3)-card I+1 := by unfold a;omega
  have hj : (p:Int)=burden (card H) q (card I) := by unfold p burden;omega
  have hA : a+card S≤card V := by unfold a;omega
  obtain ⟨W,hW,hcW⟩ := take_card (U:=diff V S) (a:=a+(card S-card (meet V S))) (by omega)
  have h₄ := h.gain W p a (fun y hy => hu y (hV _ (hW _ hy))) (by omega) (by omega)
    (fun y hy => hw y (hW _ hy).1)
  have h₅ := h.off (meet V S) p hS (fun y hy => hw y hy.1)
  have h₆ : (card W:Int)-a=(card S:Int)-card (meet V S) := by omega
  have h₇ : (card X:Int)-Z-a=card I+2-(t-r) := by omega
  rw [h₆,h₇,hj,ha,Int.natCast_add,←h₃] at h₄
  rw [hj,Int.natCast_add,←h₃] at h₅
  have h₈ := h.book.account
  have h₉ := h.book.other
  grind only

end
end OddForest
