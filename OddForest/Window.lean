import OddForest.Polynomials

/-! Signed transition margins evaluated without division. The same interpolation applies to every cycle length and to both host branches. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q l w k p t d : Int}


def twiceSpare (b q l : Int) := b*b+2*b*q+q*q-b-q+2*b*l
def needed (k l : Int) := 2*k*l+l*(l-1)+4

structure Window (b q l w k t d : Int) : Prop where
  size : k+l=2*b+q
  positive : 0<b
  rows : 0<w
  clique : d+needed k l ≤ 2*t
  linear : d+needed k l+2*b*w ≤ 2*t+twiceSpare b q l

theorem Window.interpolate (h : Window b q l w k t d) {u v r : Int}
    (hv : 0≤v) (hs : v≤u*b) (ht : u*t≤v*w+r) :
    u*b*(d+needed k l) ≤ v*twiceSpare b q l+2*b*r := by
  have hp := h.positive
  have h₁ := Int.mul_le_mul_of_nonneg_left h.clique (show 0≤u*b-v by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left h.linear hv
  have h₃ := Int.mul_le_mul_of_nonneg_left ht (show 0≤2*b by omega)
  grind only

theorem Window.unit (h : Window b q l w k t d) (hv : 0≤p) (hs : p≤b)
    (ht : t≤p*w) : b*(d+needed k l) ≤ p*twiceSpare b q l := by
  simpa using h.interpolate (u:=1) (r:=0) hv (by simpa) (by simpa)

theorem nat_double_choose (j : Nat) : 2*(chooseTwo j:Int)+(j:Int)=(j:Int)*j := by
  have h := congrArg (fun x : Nat => (x:Int)) (twiceChoose j)
  simpa using h

theorem cycle_window {l : Nat} (hf : IsOddLinearForest F) (hn : F.sum≤n)
    (he : size G=forcing F n) (hp : cycleOn G (allV n) P) (hl : P.length+l+2=F.sum) :
    Window (hubs F) F.length l (card (outside (verts P))) P.length
      (size (bipart G (outside (verts P)) (verts P)) + (countIn G (outside (verts P)) : Int))
      (2*(missing G (verts P):Int)) := by
  have hN := hf.order
  have hb := hf.pos
  have hw := cardOutside (verts P)
  rw [cardList hp.2.1] at hw
  have hq := clique_step he
  have hr := cover_step he
  rw [show F.sum-2=P.length+l by omega] at hq
  have hc := cycle_accounts G hp
  have hn' := nat_double_choose (P.length+l)
  have hn'' := nat_double_choose P.length
  have hd := nat_double_choose (hubs F+1)
  have hcover := congrArg (fun x : Nat => (x:Int)) (cover_count (by omega : hubs F≤n))
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at hcover hn' hd
  have hk : (P.length:Int)+l=2*hubs F+F.length := by omega
  have hwa : (P.length:Int)+card (outside (verts P))=n := by omega
  have h₁ : 2*(chooseTwo (P.length+l):Int) =
      2*(chooseTwo P.length:Int)+needed P.length l-4 := by
    unfold needed;grind only
  have h₂ : 2*(cover (hubs F) n:Int) + twiceSpare (hubs F) F.length l =
      2*(chooseTwo (P.length+l):Int)+2*hubs F*(card (outside (verts P)):Int) := by
    unfold twiceSpare;grind only
  exact ⟨hk,by omega,by omega,by omega,by omega⟩

end
end OddForest
