import OddForest.Tangent

/-! Exterior degree accounts on the original host. No isolated vertices are added. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {l t : Nat} {A B I H : VSet n} {a : Nat}


def shortLoss (G : Graph n) (P : WalkList n) (x : Fin n) :=
  mass (shortRows G P x) (spare G P (card (reserveSide G P x)))

def tallLoss (G : Graph n) (P : WalkList n) (x : Fin n) :=
  mass (tall G P x) (spare G P (2*valence G (verts P) x))

theorem Frame.balance (h : Frame F c G P x l t) :
    shortLoss G P x+tallLoss G P x+2*size (bipart G (outside (verts P)) (verts P))=
      card (shortRows G P x)*card (reserveSide G P x)+
        card (tall G P x)*(2*valence G (verts P) x) := by
  have h₁ := mass_spare (A:=shortRows G P x) (fun _ hy => low_degree hy)
  have h₂ := mass_spare (A:=tall G P x)
    (fun _ hy => Nat.mul_le_mul_left 2 (h.spoke.best _ h.spoke.longest.1 rfl _ hy.1))
  rw [mass_cut G (fun _ h h' => h h'),mass_diff _ (high_inside G P x)]
  unfold shortLoss tallLoss shortRows at *
  omega

def ActiveExterior (G : Graph n) (P : WalkList n) :=
  ∀y,y∉P → 0<valence G (verts P) y

theorem Frame.all_active (h : Frame F c G P x l t) (ha : ActiveExterior G P) :
    2*countIn G (outside (verts P)) ≤ l*card (outside (verts P)) := by
  have hr : ∀ Q, pathOn G (outside (verts P)) Q → Q.length≤l+1 := by
    intro Q hQ
    cases Q with
    | nil => exact False.elim (hQ.1 rfl)
    | cons y Q => exact h.rim.rooted (fun _ h => h) hQ (x:=y) rfl (ha y (hQ.2.2.1 _ List.mem_cons_self))
  have := egPathBound hr
  rw [Nat.add_mul,Nat.one_mul] at this
  omega

theorem odd_short (hy : shortRows G P x y) (hp : card (reserveSide G P x)%2=1) :
    1≤spare G P (card (reserveSide G P x)) y := by
  have := low_degree hy
  unfold spare
  omega

theorem parity_loss (hp : card (reserveSide G P x)%2=1) :
    card (shortRows G P x)≤shortLoss G P x := by
  have h := mass_ge (S:=shortRows G P x)
    (f:=spare G P (card (reserveSide G P x))) (fun _ hy => odd_short hy hp)
  rw [Nat.mul_one] at h
  exact h

theorem inactive_loss (ha : ¬ActiveExterior G P) (x : Fin n) :
    card (reserveSide G P x)≤shortLoss G P x ∧
    (card (reserveSide G P x)%2=1 →
      card (reserveSide G P x)+card (shortRows G P x)≤shortLoss G P x+1) := by
  obtain ⟨y,hy⟩ := Classical.not_forall.mp ha
  have hy₁ : y∉P := by intro h; exact hy (fun h' => False.elim (h' h))
  have hy₀ : valence G (verts P) y=0 := Nat.eq_zero_of_not_pos (fun h => hy (fun _ => h))
  have hm : shortRows G P x y := ⟨hy₁,fun h => by have := h.2;omega⟩
  unfold shortLoss
  rw [mass_remove _ hm,show spare G P (card (reserveSide G P x)) y=card (reserveSide G P x)
    by simp [spare,hy₀]]
  refine ⟨by omega,?_⟩
  intro hp
  have hh := mass_ge (S:=without (shortRows G P x) y)
    (f:=spare G P (card (reserveSide G P x))) (fun _ hy => odd_short hy.1 hp)
  rw [Nat.mul_one] at hh
  have := removeOneCard hm
  omega

theorem Frame.five (h : Frame F c G P x l t) (hb : hubs F+1<3*F.length) : 5∈F := by
  obtain ⟨a,ha,h₀,_,h₁⟩ := shortest_long h.hard.odd h.hard.long
  have ht : a+1<3 := Nat.lt_of_not_ge
    (fun hc => by have := Nat.mul_le_mul_right F.length hc;omega)
  rwa [show 2*a+3=5 by omega] at h₀

theorem Frame.five_projection (h : Frame F c G P x l t) (hb : hubs F+1<3*F.length)
    (hd : apart A B) (hv : ∀ y,A y → deg G y≤hubs F) : Projected G A B :=
  h.hard.projection h.avoids h.opt.repr ((repSize h.opt.repr).trans h.colors)
    (List.perm_cons_erase (h.five hb)).symm hd hv

theorem Frame.first_active (h : Frame F c G P x 1 t) (ha : ActiveExterior G P)
    (hy : y∉P) : valence G (outside (verts P)) y≤1 := by
  apply Nat.le_of_not_gt
  intro hr
  obtain ⟨u,v,hu,hv,hu',hv',hne⟩ := twoAdj hr
  have hp := three_out (S:=outside (verts P)) y u v hy hu hv (adjSym hu') hv' hne
  have := h.rim.rooted (fun _ h => h) hp (x:=u) rfl (ha u hu)
  contradiction


theorem active_bonus_calc {q J a u : Nat} (hq : 5≤q) (hJ : 5*q≤2*J+3)
    (ha : a=2*q-2) (hu : 5*u≤a*(a-1)+J*12) : 2*u+9≤a*J := by
  have h₁ := Int.ofNat_le.mpr hu
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (show 1≤a by omega),
    Int.natCast_one,show ((5:Nat):Int)=5 by rfl,show ((12:Nat):Int)=12 by rfl] at h₁
  have h₂ : (a:Int)=2*q-2 := by omega
  rw [h₂] at h₁
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul,h₂,show ((2:Nat):Int)=2 by rfl,
    show ((9:Nat):Int)=9 by rfl]
  have h₃ : 0≤(q:Int)-5 := by omega
  have h₄ : 0≤2*(J:Int)+3-5*q := by omega
  have := Int.mul_nonneg h₃ h₄
  have := sq_pos ((q:Int)-5)
  grind only

theorem Frame.active_bonus (h : Frame F c G P x 1 t) (ha : ActiveExterior G P)
    (hb : hubs F≤2*F.length) (hk : P.length=2*valence G (verts P) x)
    (hc : 2*F.length-2≤card (shortRows G P x)) :
    9≤shortLoss G P x := by
  let B := reserveSide G P x
  have hs := h.spoke.reserve_card
  have hh := h.parameters
  have hd := h.dim
  have he : 5*F.length≤2*card B+3 := by unfold B;omega
  have hg : card B≤2*hubs F-2 := by unfold B;omega
  obtain ⟨U,hi,hU⟩ := take_card hc
  have h₀ := h.five_projection (by omega)
    (show apart U B from fun _ hu hv => (hi _ hu).1 hv.1) (by
      intro y hy
      have ht := h.first_active ha (hi y hy).1
      rw [valence_partition G (verts P)]
      have hz : 2*valence G (verts P) y≤card B := low_degree (hi y hy)
      omega)
  by_cases hd' : ∀ y,U y → 1<valence G (verts P) y
  · have h₁ : mass U (valence G B)=mass U (valence G (verts P)) :=
      mass_eq (fun y hy => h.spoke.reserve_degree (hi y hy).1 (by have := hd' _ hy;omega))
    have h₂ := h₀.tangent 3 (by decide)
    have h₃ := active_bonus_calc (q:=F.length) (J:=card B) (a:=card U)
      (u:=mass U (valence G B)) (by omega) he hU (by simpa using h₂)
    rw [h₁] at h₃
    have h₄ := mass_spare (A:=U) (fun _ hu => low_degree (hi _ hu))
    unfold shortLoss
    apply Nat.le_trans _ (mass_mono _ hi)
    unfold B at *
    omega
  obtain ⟨z,hz⟩ := Classical.not_forall.mp hd'
  have hu : U z := Classical.byContradiction (fun h' => hz (fun h => False.elim (h' h)))
  have hz₀ : valence G (verts P) z≤1 := Nat.le_of_not_gt (fun h' => hz (fun _ => h'))
  unfold shortLoss
  rw [mass_remove _ (hi z hu)]
  unfold spare B at *
  omega

end
end OddForest
