import OddForest.SpokeMargins

/-! Contact threshold without adding auxiliary edges to the representative. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {b q k p l t w d : Int}


theorem contact_lower (h : Window b q l w k t d) (hq : 5≤q) (hb : 2*q≤b+1)
    (hl : 1≤l) (hu : l≤q-2) (hd : 0≤d) (ht : t≤(p+l)*w)
    (ht' : 4*t≤max (k+4*l) (4*p+2)*w) (hg : 2≤p → TwinLoss k p d) :
    k<3*p ∧ k+4*l<4*p := by
  have hk : k=2*b+q-l := by have := h.size;omega
  have hb₀ := h.positive
  have hw := h.rows
  have hp : 2≤p := by
    apply Int.le_of_not_gt;intro hh
    have hu₀ := h.unit (p:=1+l) (by omega) (by omega)
      (Int.le_trans ht (Int.mul_le_mul_of_nonneg_right (by omega) (by omega)))
    have hi := costSingle hq hb hl hu
    have hh := Int.mul_nonneg (show 0≤b by omega) hd
    unfold needed twiceSpare at hu₀
    rw [hk] at hu₀
    grind only
  have hs := hg hp
  have hp' : k<4*p := by
    apply Int.lt_of_not_ge;intro hh
    have hu₀ := h.unit (p:=p+l) (by omega) (by omega) ht
    have hi := narrow1 hq hb hl hu hk hp hh
    have hh := Int.mul_le_mul_of_nonneg_left (hs.early hh) (show 0≤b by omega)
    grind only
  have hh := Int.mul_le_mul_of_nonneg_left hs.late (show 0≤b by omega)
  apply Classical.byContradiction
  intro hneg
  have hc : max (k+4*l) (4*p+2)≤4*b := by omega
  have hu₀ := h.interpolate (u:=4) (r:=0) (by omega) hc
    (Int.le_trans ht' (by omega))
  rcases Int.le_total (4*p+2) (k+4*l) with hr|hr
  · rw [Int.max_eq_left hr] at hu₀
    have h₁ : 0<b*(4*needed k l+twinBound k p)-(k+4*l)*twiceSpare b q l := by
      by_cases hu' : 3*p≤k
      · exact wideA1 hq hb hl hu hk (by omega) hu'
      exact wideA2 hq hb hl hu hk (by omega) (by omega)
    grind only
  rw [Int.max_eq_right hr] at hu₀
  have h₁ : 0<b*(4*needed k l+twinBound k p)-(4*p+2)*twiceSpare b q l := by
    by_cases hu' : 3*p≤k
    · exact wideB1 hq hb hl hu hk (by omega) hu'
    exact wideB2 hq hb hl hu hk (by omega) (by omega)
  grind only

theorem Rim.trivial_charge {p l : Nat} (h : Rim G P l) (hw : 0<card (outside (verts P)))
    (hm : ∀y,y∉P → valence G (verts P) y≤p) :
    size (bipart G (outside (verts P)) (verts P))+countIn G (outside (verts P))≤
      (p+l)*card (outside (verts P)) := by
  have he := h.edges (fun _ h => h) hw
  have hf := cut_le G (X:=outside (verts P)) (Y:=verts P) (fun _ hy hh => hy hh) hm
  have hs := Nat.mul_le_mul_right (card (outside (verts P))) (show l+1≤2*l by
    have := h.positive;omega)
  rw [Nat.mul_assoc] at hs
  rw [Nat.mul_comm _ p] at hf
  rw [Nat.add_mul]
  omega

theorem Rim.max_charge {p l : Nat} (h : Rim G P l)
    (hm : ∀y,y∉P → valence G (verts P) y≤p) :
    4*(size (bipart G (outside (verts P)) (verts P))+countIn G (outside (verts P)))≤
      max (P.length+4*l) (4*p+2)*card (outside (verts P)) := by
  have hi := broad_inside G P l
  have hb := bounded_edges (G:=G) (S:=broad G P l) (p:=1) (fun _ hh => h.thin hh.1)
  have hx := h.broad_pay
  have h₁ := mass_le (A:=broad G P l) (f:=valence G (verts P)) (d:=p)
      (fun _ hh => hm _ hh.1)
  have h₂ := mass_le (A:=diff (outside (verts P)) (broad G P l))
      (f:=fun y => 4*valence G (verts P) y) (d:=P.length) (fun _ hh => Nat.le_of_not_gt
        (fun he => hh.2 ⟨hh.1,by omega,Or.inr he⟩))
  rw [mass_scale] at h₂
  let M := max (P.length+4*l) (4*p+2)
  have h₃ := Nat.mul_le_mul_right (card (broad G P l)) (show 4*p+2≤M by unfold M;omega)
  have h₄ := Nat.mul_le_mul_right (card (diff (outside (verts P)) (broad G P l)))
    (show P.length+4*l≤M by unfold M;omega)
  rw [mass_cut G (fun _ h h' => h h'),mass_diff _ hi,card_diff hi,Nat.mul_add (max _ _)]
  rw [Nat.mul_one] at hb
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm p] at h₃
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm P.length,Nat.mul_comm l] at h₄
  unfold M at *
  omega


/-- Parameters of the actual representative attached to a minimal failure. -/
structure Frame (F : List Nat) (c : Coloring n) (G : Graph n)
    (P : WalkList n) (x : Fin n) (l t : Nat) : Prop where
  hard : HardCase F n
  avoids : EvenForest.avoids c F
  opt : Optimal c G
  colors : UsesColors c=forcing F n
  spoke : TopSpoke G P x
  gap : P.length+l+2=F.sum
  dim : P.length=2*hubs F+t
  pos : 1≤l
  band : 2≤t

theorem HardCase.frame (h : HardCase F n) :
    ∃ c : Coloring n, ∃ G P x l t, Frame F c G P x l t := by
  have hn := h.host
  obtain ⟨c,G,P,x,hav,ho,he,ht⟩ := witness_spoke h.odd h.long (by omega) h.fails
  have ho' := h.odd.order
  have hq := h.many
  have hh := (long_lower h.odd h.long).2
  obtain ⟨hl,hu⟩ := cycle_range h.odd (by omega) (Or.inl (by omega)) hav ho
    ((repSize ho.repr).trans he) ht.longest
  have he' : P.length+2≠F.sum :=
    long_not_last h.odd (by omega) h.long (by omega) hav ho he ht
  exact ⟨c,G,P,x,F.sum-P.length-2,P.length-2*hubs F,h,hav,ho,he,ht,by omega,by omega,
    by omega,by omega⟩

variable {x : Fin n} {l t : Nat}

theorem Frame.parameters (h : Frame F c G P x l t) :
    5≤F.length ∧ 2*F.length≤hubs F+1 ∧ l+t=F.length ∧ 20≤P.length := by
  have := h.dim
  have := h.band
  have := h.gap
  have := h.hard.odd.order
  have := h.hard.many
  have := (long_lower h.hard.odd h.hard.long).2
  omega

theorem Frame.rim (h : Frame F c G P x l t) : Rim G P l :=
  rim_of h.avoids h.opt h.spoke.longest h.gap h.pos (by have := h.parameters;omega)

theorem Frame.window (h : Frame F c G P x l t) :
    Window (hubs F) F.length l (card (outside (verts P))) P.length
      ((size (bipart G (outside (verts P)) (verts P)) : Int)+countIn G (outside (verts P)))
      (2*(missing G (verts P) : Int)) :=
  cycle_window h.hard.odd (Nat.le_of_lt h.hard.host) ((repSize h.opt.repr).trans h.colors)
    h.spoke.longest.1 h.gap

theorem Frame.contact (h : Frame F c G P x l t) :
    P.length<3*valence G (verts P) x ∧
    P.length+4*l<4*valence G (verts P) x := by
  have hp := h.parameters
  have ht := h.band
  have hl := h.pos
  have hi := h.window
  have hw := hi.rows
  have hu := h.spoke.best P h.spoke.longest.1 rfl
  have he := Int.ofNat_le.mpr (h.rim.trivial_charge (by omega) hu)
  have he' := Int.ofNat_le.mpr (h.rim.max_charge hu)
  have hx (m n : Nat) : ((max m n : Nat):Int)=max (m:Int) (n:Int) := by omega
  simp only [Int.natCast_add,Int.natCast_mul,hx,show ((2:Nat):Int)=2 by rfl,
    show ((4:Nat):Int)=4 by rfl] at he he'
  have := contact_lower hi (by omega) (by omega) (by omega) (by omega) (by omega)
    he he' (fun h' => h.spoke.ends.twin (by omega))
  omega

theorem Frame.pay (h : Frame F c G P x l t) :
    size (bipart G (outside (verts P)) (verts P))+countIn G (outside (verts P))≤
      valence G (verts P) x*card (outside (verts P)) := by
  obtain ⟨h₁,h₂⟩ := h.contact
  have hz := h.rim.broad_charge (a:=1) (h.spoke.best P h.spoke.longest.1 rfl)
    (by omega) (by intro;omega)
  rw [Nat.one_mul,Nat.mul_comm (card _)] at hz
  exact hz

end
end OddForest
