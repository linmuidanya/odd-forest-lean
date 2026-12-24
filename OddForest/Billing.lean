import OddForest.Rejoin

/-! The two simultaneous missing-edge budgets for the retained vertices. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {B O H X K : VSet n} {x y z : Fin n} {b l t : Nat}


theorem bill_cast (G : Graph n) (hd : apart H X) :
    2*(bill G H X:Int)+2*countIn G (unionV H X) =
      card H*((card H:Int)-1+2*card X) + 2*countIn G X := by
  have h₁ := congrArg (fun a : Nat => (a:Int)) (bill_count G hd)
  have h₂ := congrArg (fun a : Nat => (a:Int)) (twiceChoose (card H))
  simp only [Int.natCast_add, Int.natCast_mul, show ((2:Nat):Int)=2 by rfl] at h₁ h₂
  grind only

theorem quiet_zero (hq : quiet G S) : countIn G S=0 := by
  have h₁ := covered_edges (G:=G) (S:=S) (A:=fun _ => False) (p:=0)
    (fun _ h => h.elim) (fun u hu v hv => hq u hu.1 v hv.1) (fun _ h => h.elim)
  omega

def rebate (F : List Nat) (n : Nat) : Int :=
  2*((forcing F n:Int)-cover (hubs F) n-2)

theorem Frame.rebate_nonneg (h : Frame F c G P x l t) :
    0≤rebate F n := by
  have he := (repSize h.opt.repr).trans h.colors
  have hc := cover_step he
  unfold rebate
  omega

theorem Frame.rebate_clique (h : Frame F c G P x l t) :
    (hubs F:Int)*(3*(hubs F:Int)+4*F.length-7)+F.length*((F.length:Int)-1) ≤
      2*(hubs F:Int)*((n:Int)-hubs F-3)+rebate F n := by
  have he := (repSize h.opt.repr).trans h.colors
  have hc := clique_step he
  have hf := h.hard.odd.order
  have hn := h.hard.host
  rw [he,show F.sum-2=2*hubs F+F.length by omega] at hc
  have hc' : (chooseTwo (2*hubs F+F.length):Int)+2≤forcing F n := by omega
  have hl := cover_cast (show hubs F≤n by omega)
  have hu := congrArg (fun a : Nat => (a:Int)) (twiceChoose (2*hubs F+F.length))
  simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at hu
  unfold rebate
  grind only

theorem Frame.energy (h : Frame F c G P x l t)
    (hr : unionV H X=unionV (verts P) (tall G P x)) (hd : apart H X)
    (hb : card H=hubs F) :
    2*(countIn G X:Int)-2*bill G H X =
      4+rebate F n+(2*(hubs F:Int)-card (reserveSide G P x))*card (shortRows G P x)
        +shortLoss G P x-2*countIn G (outside (verts P)) := by
  have h₀ := bill_cast G hd
  rw [hr,hb] at h₀
  have hc := h.rejoin_card hr hd
  rw [hb] at hc
  have hn : (n:Int)=hubs F+(card X:Int)+card (shortRows G P x) := by omega
  have h₁ := congrArg (fun a : Nat => (a:Int)) h.rejoin_count
  simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at h₁
  have hl := cover_cast (show hubs F≤n by omega)
  unfold rebate
  grind only

theorem Chosen.both (h : Chosen G B O K) :
    2*(bill G B O:Int)+2*countIn G (unionV K O) =
      2*bill G (diff B K) (unionV K O)+card K*(2*(card (unionV K O):Int)-1-card K) := by
  have h₁ := bill_cast G h.apartBO
  have h₂ := bill_cast G h.separate
  rw [h.rejoin] at h₂
  rw [quiet_zero h.still] at h₁
  have hc := congrArg (fun a : Nat => (a:Int)) (card_diff h.sub)
  have hd := congrArg (fun a : Nat => (a:Int))
    (card_union (fun v hv => h.apartBO v (h.sub v hv) : apart K O))
  simp only [Int.natCast_add,Int.natCast_zero] at hc hd h₁
  grind only


structure Ready (G : Graph n) (H X : VSet n) (q Z : Nat) : Prop where
  large : 5≤q
  order : 2*q≤card H+1
  coverOrder : Z+2≤q
  room : card H+q+3≤card X
  apartHX : apart H X
  abundant : bill G H X+2≤countIn G X
  exchange : ∀ v, H v → countIn G X≤Z*valence G X v
  covered : ∃ K, card K=Z ∧ inside K X ∧ quiet G (diff X K)

theorem Frame.ready (h : Frame F c G P x l t)
    (hk : Chosen G (reserveSide G P x) (otherSide G P x) K)
    (hb : card (diff (reserveSide G P x) K)=hubs F) :
    Ready G (diff (reserveSide G P x) K) (unionV K (otherSide G P x)) F.length (card K) := by
  have hr := hk.rejoin.trans h.rejoin
  have hc := h.rejoin_card hr hk.separate
  have hp := h.positive
  have ht := h.parameters
  have hs := h.spoke.reserve_card
  have hd := h.dim
  have h₀ := h.pos
  have hi := card_diff hk.sub
  have hn := h.retained
  have hu := h.hard.odd.order
  refine ⟨ht.1,by omega,by omega,by omega,hk.separate,?_,fun _ => hk.exchange,?_⟩
  · have he := h.energy hr hk.separate hb
    have h₁ := h.rebate_nonneg
    have h₂ := h.raise.peel
    have h₃ := Int.ofNat_le.mpr h₂
    rw [Int.natCast_mul] at h₃
    have hh := Int.mul_le_mul_of_nonneg_right
      (show 2*(l:Int)≤2*(hubs F:Int)-card (reserveSide G P x) by omega)
      (show 0≤(card (shortRows G P x):Int) by omega)
    grind only
  refine ⟨K,rfl,fun _ => Or.inl,?_⟩
  exact fun u hu v hv => hk.still u (hu.1.resolve_left hu.2) v (hv.1.resolve_left hv.2)

end
end OddForest
