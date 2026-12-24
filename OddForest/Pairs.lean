import OddForest.RootSpacing
import OddForest.TwoTriples

/-! Exactness for two odd components. Interpolation compares the two palettes without rounding the transition host. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x : Fin n} {b k p w m d D q s r v t : Nat}


theorem last_interpolate (hk : k=2*b+q) (hn : k+w=n) (hv : v≤b)
    (hc : chooseTwo k+2≤s) (hl : cover b n+2≤s)
    (hu : s+D ≤ chooseTwo k+v*w+r) :
    b*(2*D+4)+v*(b+q) ≤ v*(b*b+2*b*q+q*q)+2*b*r := by
  have h1 := Nat.mul_le_mul_left (b-v) hc
  have h2 := Nat.mul_le_mul_left v hl
  have h3 := Nat.mul_le_mul_left b hu
  have h4 := Nat.sub_add_cancel hv
  have h5 := cover_count (show b≤n by omega)
  have h6 := twiceChoose k
  have h7 := twiceChoose (b+1)
  have he : b*(2*D+4)+v*(b+q)+
      2*((b-v)*s+v*s)+2*(b*(chooseTwo k+v*w+r)) =
      v*(b*b+2*b*q+q*q)+2*b*r+2*(b*(s+D))+
      2*((b-v)*(chooseTwo k+2)+v*(cover b n+2)) := by
    clear hc hl hu h1 h2 h3
    grind
  omega

theorem pair_small_loss {I J : VSet n} (h : DoubleEnds G S I J k p)
    (hp : 2≤p) (hk : 2*p+1≤k) :
    p*(k-p-1)+(p-2)≤ 2*missing G S := by
  let d := card (diff I J)
  by_cases hd : 2≤d
  · have := h.loss_second hp (show _=d from rfl) hd
    have := Nat.mul_le_mul_right (p-1) hd
    omega
  have h1 := h.loss_first hp (show _=d from rfl)
  rw [show max 2 d=2 by omega] at h1
  have := Nat.le_mul_of_pos_right (p-2) (show 0<k-2*p by omega)
  omega

theorem pair_big_loss {I J : VSet n} (h : DoubleEnds G S I J (2*b+2) b)
    (hb : 2≤b) :
    b*(b+1)+2*(b-2)≤2*missing G S := by
  let d := card (diff I J)
  by_cases hd : 2≤d
  · have h1 := h.loss_second hb (show _=d from rfl) hd
    rw [show 2*b+2-b-1=b+1 by omega] at h1
    have := Nat.mul_le_mul_right (b-1) hd
    omega
  have h1 := h.loss_first hb (show _=d from rfl)
  rw [show max 2 d=2 by omega, show 2*b+2-b-1=b+1 by omega,show 2*b+2-2*b=2 by omega] at h1
  omega

theorem pair_low (hk : k=2*b+2) (hn : k+w=n) (hp : 2≤p) (hbp : p<b)
    (hc : chooseTwo k+2≤s) (hl : cover b n+2≤s)
    (hu : s+D ≤ chooseTwo k+p*w) (hd : p*(k-p-1)+(p-2)≤2*D) : False := by
  have h0 := last_interpolate hk hn (Nat.le_of_lt hbp) hc hl (r:=0) (by simpa using hu)
  have h1 := Nat.mul_le_mul_left b hd
  have hg : b*(p*(k-p-1)+(p-2))+4*b+p*(b+2) =
    p*(b*b+2*b*2+2*2)+b*p*(b-p-1)+2*(b-p) := by
    have h2 := Nat.sub_add_cancel hp
    have h3 := Nat.sub_add_cancel (by omega : 1≤k-p)
    have h4 := Nat.sub_add_cancel (by omega : p≤k)
    have h5 := Nat.sub_add_cancel (by omega : p≤b)
    have h6 := Nat.sub_add_cancel (by omega : 1≤b-p)
    clear h0 h1 hu hc hl
    grind
  rw [Nat.mul_add b (2*D),Nat.mul_comm b 4,
    Nat.mul_zero,Nat.add_zero] at h0
  omega

theorem pair_middle (hk : k=2*b+2) (hn : k+w=n) (hb : 3≤b)
    (hc : chooseTwo k+2≤s) (hl : cover b n+2≤s)
    (hu : s+D ≤ chooseTwo k+(b-1)*w+2) (hd : b*(b+1)+2*(b-2)≤2*D) : False := by
  have h0 := last_interpolate hk hn (Nat.sub_le b 1) hc hl hu
  have h1 := Nat.mul_le_mul_left b hd
  have hg : b*(b*(b+1)+2*(b-2))+4*b+(b-1)*(b+2) =
    (b-1)*(b*b+2*b*2+2*2)+2*b*2+(b-1)*(b-2) := by
    have h2 := Nat.sub_add_cancel (by omega : 2 ≤ b)
    have h3 := Nat.sub_add_cancel (by omega : 1 ≤ b)
    grind
  have := Nat.mul_pos (show 0<b-1 by omega) (show 0<b-2 by omega)
  rw [Nat.mul_add b (2*D),Nat.mul_comm b 4] at h0
  omega

theorem shortest_pair (hf : IsOddLinearForest F) (hq : F.length=2) (hn : 3∉F) :
    3≤hubs F ∧ ∃ a, 2*a+3 ∈ F ∧ 2*a+3<F.sum ∧ 2*a≤hubs F-1 := by
  obtain ⟨u,v,h⟩ : ∃ u v, F=[u,v] := by
    match F with
    | [u,v] => exact ⟨u,v,rfl⟩
    | [] | [_] | _::_::_::_ => simp at hq
  subst F
  have hu := hf.2 u (by simp)
  have hv := hf.2 v (by simp)
  have hs := hf.order
  simp at hq hn hs
  refine ⟨by omega,?_⟩
  by_cases h : u≤v
  · refine ⟨(u-3)/2,?_,?_,?_⟩ <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false,List.sum_cons,List.sum_nil] <;> omega
  refine ⟨(v-3)/2,?_,?_,?_⟩ <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false,List.sum_cons,List.sum_nil] <;> omega

theorem two_odd_long (hf : IsOddLinearForest F) (hq : F.length=2) (h3 : 3∉F)
    (hn : F.sum≤n) : antiRamsey n F = target F n := by
  obtain ⟨hb,a,ha,ha',ha''⟩ := shortest_pair hf hq h3
  have hN := hf.order
  apply (exact_iff hf hn).2
  intro c he
  apply Classical.byContradiction
  intro hav
  obtain ⟨G,ho⟩ := optimal_exists c
  have hsize := (repSize ho.repr).trans he
  obtain ⟨Q,hQ⟩ := cycle_exists hf hn hsize (by omega)
  have := cycle_range hf hn (.inl (by omega)) hav ho hsize hQ
  obtain ⟨P,x,ht,hlen⟩ := top_spoke_exists hQ (by omega)
  have hp := ht.longest
  have hk : P.length=2*hubs F+2 := by omega
  have hl : P.length+2=F.sum := by omega
  have hw := cardOutside (verts P)
  rw [cardList hp.1.2.1] at hw
  obtain ⟨hmin,hzero⟩ := last_active hf hn (by omega) hav ho he ht hl
  have hz := double_step G P x ht.external
  obtain ⟨hupper,hrep⟩ := repeated_bound hav ho.repr hp hl ha ha'
  have hcut := cut_repeated G P
  have hcount := cycle_accounts G hp.1
  have hend := ht.ends
  have hc := clique_step hsize
  rw [show F.sum-2=P.length by omega] at hc
  have hlin := cover_step hsize
  by_cases h : valence G (verts P) x < hubs F
  · have hcut' := cut_le G (X:=outside (verts P)) (Y:=verts P)
      (fun _ h h' => h h') (fun _ hy => ht.best P hp.1 rfl _ hy)
    rw [Nat.mul_comm] at hcut'
    exact pair_low hk hw hmin h hc hlin (by omega : size G+missing G (verts P)≤_)
      (pair_small_loss hend hmin (by omega))
  by_cases heq : valence G (verts P) x=hubs F
  · rw [heq,hk] at hend
    have hdu : card (doubled G P) ≤ hubs F-1 := by
      have h := Nat.mul_le_mul_left a
        (show P.length-2*card (roots G P)≤2 by omega)
      omega
    have haux := Nat.mul_le_mul_right (card (outside (verts P))-1) hdu
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub (hubs F-1),Nat.mul_one] at haux
    have hlow := Nat.le_mul_of_pos_right (hubs F-1)
      (show 0<card (outside (verts P)) by omega)
    have hhigh := Nat.le_mul_of_pos_right (card (doubled G P))
      (show 0<card (outside (verts P)) by omega)
    exact pair_middle hk hw hb hc hlin (by omega : size G+missing G (verts P)≤_)
      (pair_big_loss hend (by omega))
  have hu : P.length-2*card (roots G P)=0 := by omega
  rw [hu,Nat.mul_zero] at hrep
  rw [Nat.eq_zero_of_le_zero hrep,Nat.zero_mul] at hcut
  have hd := hend.basic hmin
  rw [show valence G (verts P) x = hubs F+1 by omega,
    show P.length-(hubs F+1)-1=hubs F by omega] at hd
  have := Nat.mul_le_mul_right (hubs F) (show 4≤hubs F+1 by omega)
  omega

/-- The anti-Ramsey formula for all pairs of odd paths of order at least three. -/
theorem two_odd (hf : IsOddLinearForest F) (hq : F.length=2) (hn : F.sum≤n) :
    antiRamsey n F = target F n := by
  by_cases h3 : 3∈F
  · exact pair_with_triple hf hq h3 hn
  exact two_odd_long hf hq h3 hn

end
end OddForest
