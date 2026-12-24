import OddForest.RaiseMargins

/-! Every minimal failure forces strictly more than b actual spokes, including on the clique side. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q a k p l t w d : Int}


theorem Window.above_third (h : Window b q l w k t d)
    (hq : 5≤q) (hb : 2*q≤b+1) (hl : 1≤l) (hu : l≤q-2)
    (hg : TwinLoss k p d) (hp : k<3*p) (ht : t≤p*w) :
    3*b-q+l<3*p := by
  apply Int.lt_of_not_ge
  intro hn
  have hx := hg.pos
  have hm := h.size
  have hi := h.unit (by omega) (by omega) ht
  have hh := Int.mul_le_mul_of_nonneg_left hg.late (show 0≤b by omega)
  have h₁ := margin_mid hq hb hl hu (show k=2*b+q-l by omega) (by omega) hn
  grind only

theorem Window.surplus (h : Window b q l w k t d)
    (hq : 5≤q) (ha : 2≤a) (hb : a*q≤b+1) (hl : 1≤l) (hu : l≤q-2)
    (hg : TwinLoss k p d) (hp : 3*b-q+l<3*p)
    (ht : (q-l-1+3*(p-b))*w+2*t≤2*p*w+(q-l-1+3*(p-b))*a) :
    b<p := by
  apply Int.lt_of_not_ge
  intro hn
  have hx := hg.pos
  have hm := h.size
  have hq' := Int.mul_le_mul_of_nonneg_right ha (show 0≤q by omega)
  let z := q-l-1+3*(p-b)
  have h₀ : 2*t≤(2*p-z)*w+z*a := by unfold z;grind only
  have hi := h.interpolate (by unfold z;omega) (by unfold z;omega) h₀
  have hh := Int.mul_le_mul_of_nonneg_left hg.late (show 0≤b by omega)
  have h₁ := margin_last hq ha hb hl hu (show k=2*b+q-l by omega) (by omega) hn
  unfold z at hi
  grind only

variable {x : Fin n} {l t : Nat}

theorem Frame.twin (h : Frame F c G P x l t) :
    TwinLoss P.length (valence G (verts P) x) (2*(missing G (verts P):Int)) :=
  h.spoke.ends.twin (by have := h.parameters;have := h.contact;omega)

theorem Frame.above (h : Frame F c G P x l t) :
    3*hubs F<t+3*valence G (verts P) x := by
  have hp := h.parameters
  have ht := h.band
  have hl := h.pos
  have hi := h.window
  have hc := h.contact
  have h₁ := hi.above_third (by omega) (by omega) (by omega) (by omega) h.twin
    (by omega) (by simpa using Int.ofNat_le.mpr h.pay)
  omega

theorem Frame.raise (h : Frame F c G P x l t) : Raised F c G P x l t := by
  have := h.above
  have := h.parameters
  have := h.pos
  have := h.band
  have := h.dim
  have := h.spoke.reserve_card
  exact ⟨h,by omega⟩

theorem Frame.positive (h : Frame F c G P x l t) :
    hubs F < valence G (verts P) x := by
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨q,hb,hq,hk⟩ := h.parameters
  have hu := h.band
  have hl := h.pos
  have ht := h.above
  have hi := h.window
  have hc := h.spoke.reserve_card
  have hd := h.dim
  obtain ⟨a,ha,hk',_,ha'⟩ := shortest_long h.hard.odd h.hard.long
  have hperm : ((2*(a+1)+1)::F.erase (2*a+3)).Perm F := by
    rw [show 2*(a+1)+1=2*a+3 by omega]
    exact (List.perm_cons_erase hk').symm
  have h₂ : a+1+2*t≤hubs F+1 := by
    have := Nat.mul_le_mul_left (a-1) (show 1≤F.length by omega)
    rw [Nat.mul_one] at this
    rw [show a+1=(a-1)+2 by omega,Nat.add_mul] at ha'
    omega
  let z := t+3*valence G (verts P) x-1-3*hubs F
  have hpay := h.raise.collect (d:=z) (by omega) hperm hx
    (by unfold z;omega) (by unfold z;omega) (by unfold z;omega) (by unfold z;omega)
  have he : (z:Int)=(F.length:Int)-l-1+3*((valence G (verts P) x:Int)-hubs F) := by
    unfold z; omega
  have hpay' := Int.ofNat_le.mpr hpay
  simp only [Int.natCast_add,Int.natCast_mul,he,Int.natCast_one,
    show ((2:Nat):Int)=2 by rfl] at hpay'
  have h₃ := hi.surplus (a:=((a:Int)+1)) (by omega) (by omega)
    (by simpa using Int.ofNat_le.mpr ha') (by omega) (by omega) h.twin (by omega) hpay'
  omega

end
end OddForest
