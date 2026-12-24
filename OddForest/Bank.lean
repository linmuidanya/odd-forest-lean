import OddForest.SmallSlots

/-! Translating the original cut to the hypotheses of the two numerical assignment tests. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H X U V : VSet n} {L D R : WalkList n} {x y z : Fin n} {a b ρ : Nat} {slots blocks : List (WalkList n)} {q : Nat} {f : Fin n → Nat} {I : VSet slots.length} {i : Fin slots.length} {Z : Nat} {t r L₀ β ψ C : Int}


structure Bank (G : Graph n) (H X : VSet n) (q Z : Nat) (t r L β ψ C : Int) : Prop
    extends Ready G H X q Z where
  book : HallBook (card H) q t r ((card X:Int)-3) L β ψ (countIn G X) (bill G H X) C
  count : t-r=Z
  cost : ∀ A a, inside A X → card A+Z+2≤card X →
    (∀ v,A v → a≤2*width G H v) →
      (card A:Int)*a+((card X:Int)-Z-card A)*(t-2*r)≤2*C

section
variable {l t : Nat} {K : VSet n}

theorem Frame.bank (h : Frame F c G P x l t)
    (hk : Chosen G (reserveSide G P x) (otherSide G P x) K)
    (hb : card (diff (reserveSide G P x) K)=hubs F) :
    Bank G (diff (reserveSide G P x) K) (unionV K (otherSide G P x)) F.length (card K) t
      ((valence G (verts P) x:Int)-hubs F) (card (shortRows G P x)) (rebate F n)
      (surcharge G P x l) (bill G (reserveSide G P x) (otherSide G P x)) := by
  have h₁ := h.spoke.reserve_card
  have h₂ := card_diff hk.sub
  have h₃ := h.dim
  have h₄ := h.spoke.ends.spaced
  refine ⟨h.ready hk hb,h.book hk hb,by omega,?_⟩
  intro A a hi hc hf
  have hm := card_union (fun v hv => hk.apartBO v (hk.sub v hv) :
    apart K (otherSide G P x))
  have he := Int.ofNat_le.mpr (hk.shadow_cost h.shadow hi (by omega) hf)
  simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at he
  rw [show (card (unionV K (otherSide G P x)):Int)-card K-card A =
        ((card (otherSide G P x)-card A:Nat):Int) by omega,
      show (t:Int)-2*((valence G (verts P) x:Int)-hubs F)=
        ((P.length-2*valence G (verts P) x:Nat):Int) by omega]
  exact he

end

theorem Bank.degree (h : Bank G H X q Z t r L₀ β ψ C) (hx : H x) :
    6≤valence G X x := by
  have hm := h.exchange x hx
  have ht := width_sum G X x
  have hd := mass_bill G h.apartHX
  rw [mass_remove _ hx] at hd
  have he := h.book.min (u:=valence G X x) (by
    rw [h.count]
    simpa using Int.ofNat_le.mpr hm) (by omega)
  omega

theorem Bank.too_large (h : Bank G H X q Z t r L₀ β ψ C)
    (hp : Positions H D q slots) (hk : Ranked G H X D)
    (hu : inside U X) (hc : card U+3=card X) (hb : Blocked G U slots I V) :
    ∃ v, H v ∧ valence G X v≤card I+2 := by
  have h₀ := h.large
  have h₁ := h.order
  obtain ⟨u,hu'⟩ := cardPos (show 0<card H by omega)
  obtain ⟨v,hv,hmin⟩ := attainMin hu' (valence G X)
  by_cases hx : valence G X v≤card I+2
  · exact ⟨v,hv,hx⟩
  let ρ := valence G X v-(card I+2)
  let a := card U+1-card I
  have hj := hb.pos
  have hl := hp.number
  have hr := h.room
  have ht := cardOutside I
  have ha : a+card I=card U+1 := by unfold a;omega
  have hv₀ : valence G X v=card I+2+ρ := by unfold ρ;omega
  have hdeg : ∀ y,H y → card I+ρ≤valence G U y+1 := by
    intro y hy
    have hh := hmin y hy
    rw [valence_add G hu y] at hh
    have := valence_le G (diff X U) y
    have := card_diff hu
    omega
  have hd {i : Fin slots.length} (hi : I i) := hb.localGap hp hu hdeg (by omega) ha hi
  obtain ⟨i,hi⟩ := cardPos (show 0<card I by omega)
  have hρ := (hd hi).1
  obtain ⟨hI,hc'⟩ := hp.ordered hk h.apartHX hj (fun _ hv => (hd hv).2)
  have he := Int.ofNat_le.mpr (h.exchange v hv)
  rw [hv₀,Int.natCast_mul,Int.natCast_add,Int.natCast_add] at he
  have hw := Int.ofNat_le.mpr hc'
  have hm : ((max 2 (card I):Nat):Int)=max 2 (card I:Int) := by omega
  simp only [Int.natCast_add,Int.natCast_mul,hm,show ((2:Nat):Int)=2 by rfl] at hw
  have he' : (((a-2*ρ):Nat):Int)=((card X:Int)-3)-card I+1-2*ρ := by omega
  rw [he'] at hw
  exact False.elim (h.book.small (j:=card I) (ρ:=ρ) (by omega) (by omega)
    (by omega) (by omega) (by rw [h.count];exact he) hw)


def burden (b q j : Int) := max j (2*(j+q-b))

structure BadSize (b q t r m L β ψ j : Int) : Prop where
  low : 4≤j
  high : j+1≤b+q
  raw : burden b q j*(m-j+1)+4+β+(b-2*q+t+r)*L+ψ ≤
    2*(t-r)*(j+2)
  strong : t-r≤j →
    burden b q j*(m-j+1)+(j+2-(t-r))*(t-2*r)+4+β+(b-2*q+t+r)*L+ψ ≤
    (t-r)*(2*m+5-(t-r))

theorem Bank.bad (h : Bank G H X q Z t r L₀ β ψ C) (hp : Positions H D q slots)
    (hk : Ranked G H X D) (hu : inside U X) (hc : card U+3=card X)
    (hb : Blocked G U slots I V) :
    BadSize (card H) q t r ((card X:Int)-3) L₀ β ψ (card I) := by
  obtain ⟨v,hv,hv'⟩ := h.too_large hp hk hu hc hb
  have hmin := h.degree hv
  have hlen := hp.number
  have hr := h.room
  have ht := cardOutside I
  have hh := hb.many
  let p := max (card I) (2*(card I+q-card H))
  have he : (p:Int)=burden (card H) q (card I) := by unfold p burden;omega
  have hw (w : Fin n) (h' : V w) : p≤2*width G H w := by
    have hi := hb.weight hp.basic h'
    have hj := hp.more hb h'
    unfold p;omega
  obtain ⟨A,hA,hcA⟩ := take_card (U:=V) (a:=card U+1-card I) (by omega)
  have hAX : inside A X := fun y hy => hu y (hb.part y (hA y hy))
  have hl : (card A:Int)=(card X:Int)-3-card I+1 := by omega
  have hD := h.book.account
  have hB := h.book.other
  refine ⟨by omega,by omega,?_,?_⟩
  · have h₁ := mass_ge (S:=A) (p:=p) (f:=fun w => 2*width G H w) (fun w hy => hw w (hA _ hy))
    rw [mass_scale] at h₁
    have h₂ := sub_width G (fun v hx hh => h.apartHX v hh hx : apart X H) hAX
    have h₃ : card A*p≤2*bill G H X := by unfold bill; omega
    have h₄ := Int.ofNat_le.mpr h₃
    have h₅ := Int.ofNat_le.mpr (Nat.le_trans (h.exchange v hv) (Nat.mul_le_mul_left Z hv'))
    simp only [Int.natCast_mul,Int.natCast_add,show ((2:Nat):Int)=2 by rfl,he,hl] at h₄ h₅
    rw [←h.count] at h₅
    grind only
  intro h'
  rw [h.count] at h'
  have h₁ := h.cost A p hAX (by omega) (fun w hy => hw w (hA _ hy))
  rw [he,hl,←h.count] at h₁
  grind only

end
end OddForest
