import OddForest.SuccessorLoss
import OddForest.Last

/-! The cycle of maximum permitted order. Repeated roots cannot occur at either end of a shorter prescribed segment. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y a b : Fin n} {k i q w : Nat}


theorem last_budget {b q k s : Nat} (hq : q≤b) (hb : 2≤b) (hk : k=2*b+q)
    (_hn : k+2≤n) (hc : chooseTwo k+2 ≤ s) (hl : cover b n+2 ≤ s) :
    chooseTwo k+n+4 ≤ s+2*k := by
  by_cases h : n+2≤2*k
  · omega
  let u := 2*k-3
  have h1 : u+3=2*k := by unfold u;omega
  have hg := cover_growth (show u≤n by omega) (show b≤u by omega)
  have he := branch_identity (show b≤u by omega) q
  rw [←hk] at he
  have hnum : numerator b q ≤ u*(2*b) := by
    have hz := numerator_eq b q
    have hb2 := Nat.sub_add_cancel hb
    have hq1 := Nat.sub_add_cancel hq
    have hp : numerator b q + 2*b*(b-2)+(b-q)*(b+q-1) = u*(2*b) := by
      have := Nat.sub_add_cancel (show 1≤b+q by omega)
      grind
    omega
  have hm := Nat.mul_le_mul_right (n-u) (show 1≤b by omega)
  omega

theorem last_active (hf : IsOddLinearForest F) (hn : F.sum≤n) (hb : F.length ≤ hubs F)
    (hav : avoids c F) (ho : Optimal c G) (he : UsesColors c=forcing F n)
    (ht : TopSpoke G P x) (hl : P.length+2=F.sum) :
    2≤valence G (verts P) x ∧ countIn G (outside (verts P))=0 := by
  have hq := hf.1
  have hN := hf.order
  have hp := ht.longest.1
  have hw := cardOutside (verts P)
  have hcard := cardList hp.2.1
  rw [hcard] at hw
  have hd := dense_obstruction (S:=verts P) hav ho.repr hn he (by omega) (by omega)
  have hsize := (repSize ho.repr).trans he
  have hc := clique_step hsize
  rw [show F.sum-2=P.length by omega] at hc
  have h₁ := last_budget hb (by omega) (by omega) (by omega) hc (cover_step hsize)
  have h₂ := cycle_accounts G hp
  have hs := sparse_alternative hav ho hp hl
  have hz : countIn G (outside (verts P))=0 := by omega
  have hcross := cut_le G (X:=outside (verts P)) (Y:=verts P)
    (fun _ h h' => h h') (fun y hy => ht.best P hp rfl y hy)
  refine ⟨?_,hz⟩
  apply Nat.le_of_not_gt
  intro h
  have := Nat.mul_le_mul_left (card (outside (verts P)))
    (show valence G (verts P) x≤1 by omega)
  omega

def roots (G : Graph n) (P : WalkList n) : VSet n :=
  fun z => z∈P ∧ 0<valence G (outside (verts P)) z

def doubled (G : Graph n) (P : WalkList n) : VSet n :=
  fun z => z∈P ∧ 2≤valence G (outside (verts P)) z

theorem root_dest (hx : roots G P a) :
    ∃ x, x∉P ∧ adj G a x :=
  cardPos (S:=contacts G (outside (verts P)) a) hx.2

theorem root_inside (G : Graph n) (P : WalkList n) : inside (roots G P) (verts P) :=
  fun _ ha => ha.1

theorem doubled_root (G : Graph n) (P : WalkList n) : inside (doubled G P) (roots G P) :=
  fun _ ha => ⟨ha.1,Nat.lt_of_lt_of_le (by decide : 0<2) ha.2⟩

theorem double_step (G : Graph n) (P : WalkList n) (x : Fin n) (hx : x∉P) :
    valence G (verts P) x ≤ card (roots G P) :=
  cardMono (S:=contacts G (verts P) x) (fun _ h => ⟨h.1,valence_pos
    (S:=outside (verts P)) hx (adjSym h.2)⟩)

theorem spaced_roots (hav : avoids c F) (hr : rep c G)
    (hp : longestCycle G (allV n) P) (hl : P.length+2=F.sum) (ha : roots G P a) :
    ¬roots G P (step P a 1) := by
  intro hb
  obtain ⟨x,hx,hx'⟩ := root_dest ha
  obtain ⟨y,hy,hy'⟩ := root_dest hb
  have hne : y≠x := by
    intro h;subst y
    exact nonconsecutive hp hx ha.1 (adjSym hx') (adjSym hy')
  have hQ := start_cycle hp.1 (step P a 1)
  have h1 := start_head (step_mem ha.1 1)
  have h2 := start_end (step_mem ha.1 1)
  rw [step_inverse hp.1.2.1 _ (by have := hp.1.1;omega)] at h2
  have hperm := start_perm P (step P a 1)
  have hh := path_short hav hr (by omega) (attach_ends (openCycle hQ).1 h1 h2
    (fun h => hy (hperm.mem_iff.mp h)) (fun h => hx (hperm.mem_iff.mp h)) (adjSym hy') hx' hne)
  simp at hh
  omega

theorem double_forbidden (hav : avoids c F) (hr : rep c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum) (ha : doubled G P a)
    (hk : k∈F) (hmin : 3≤k) (hmax : k<F.sum) :
    ¬roots G P (step P a (k-3)) := by
  intro hb
  obtain ⟨y,hy,hy'⟩ := root_dest hb
  obtain ⟨s,t,hs,ht,hs',ht',hst⟩ := twoAdj ha.2
  obtain ⟨x,hx,hx',hne⟩ : ∃ x, x∉P ∧ adj G a x ∧ x≠y := by
    by_cases h : s=y
    · subst y;exact ⟨t,ht,ht',hst.symm⟩
    exact ⟨s,hs,hs',h⟩
  obtain ⟨U,V,h,hu,hv,huL,h1,h2,_⟩ := two_arcs hp ha.1
    (show 0<k-2 by omega) (by omega)
  rw [show k-2-1=k-3 by omega] at h2
  have hu' := attach_ends hu h1 h2
     (fun h' => hx (h.mem_iff.mp (List.mem_append_left _ h')))
     (fun h' => hy (h.mem_iff.mp (List.mem_append_left _ h'))) (adjSym hx') hy' hne
  have hd := (List.nodup_append.mp (h.symm.nodup hp.2.1)).2.2
  have hlen := h.length_eq
  rw [List.length_append] at hlen
  apply hav
  apply repCopy hr
  apply two_pieces hk hu' hv _ (by simp;omega) (by omega)
  intro z hz hz'
  have hP := h.mem_iff.mp (List.mem_append_right U hz')
  simp [verts] at hz
  rcases hz with rfl|hz|rfl
  · contradiction
  · exact hd z hz z hz' rfl
  contradiction

def unfilled (P : WalkList n) (A : VSet n) :=
  diff (verts P) (unionV A (side P A 1))

def exits (P : WalkList n) (A : VSet n) (k : Nat) : VSet n :=
  fun x => A x ∧ ¬A (step P x (2*k))

/-- Telescoping the loss after each step of length two avoids choosing
a first run in a cyclic sequence. -/
theorem exits_card {A : VSet n} (hp : P.Nodup) (hn : 1≤P.length) (hi : inside A (verts P))
    (hs : ∀ x, A x → ¬A (step P x 1)) (hk : 2*k≤P.length) :
    card (exits P A k) ≤ k*card (unfilled P A) := by
  induction k with
  | zero =>
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨x,hx,hx'⟩ := cardPos (show 0<card (exits P A 0) by simpa using h)
    simp [hx] at hx'
  | succ k ih =>
    let U := diff (exits P A (k+1)) (exits P A k)
    have hbound : card U ≤ card (unfilled P A) := by
      apply card_inject U _ (f:=fun x => step P x (2*(k+1)))
      · rintro x ⟨⟨hx,hx'⟩,hh⟩
        have h : A (step P x (2*k)) := Classical.byContradiction (fun h => hh ⟨hx,h⟩)
        refine ⟨step_mem (hi _ hx) _,?_⟩
        rintro (h'|⟨y,hy,he⟩)
        · contradiction
        have hu : step P x (2*(k+1)) = step P (step P (step P x (2*k)) 1) 1 := by
          rw [step_add hp,step_add hp,show 2*(k+1)=2*k+(1+1) by omega]
        have hy' := step_inj hp hn (he.trans hu)
        exact hs _ h (hy' ▸ hy)
      · exact fun _ _ _ _ he => step_inj hp hk he
    have hsub : inside (exits P A (k+1)) (unionV (exits P A k) U) := by
      intro v hv;by_cases h : exits P A k v
      · exact Or.inl h
      exact Or.inr ⟨hv,h⟩
    have := cardMono hsub
    have := card_union_le (exits P A k) U
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

theorem gap_card {A : VSet n} (hp : P.Nodup) (hn : 1≤P.length) (hi : inside A (verts P))
    (hs : ∀ x, A x → ¬A (step P x 1)) :
    2*card A + card (unfilled P A) = P.length := by
  have hd : apart A (side P A 1) := by
    rintro _ ha ⟨x,hx,rfl⟩
    exact hs x hx ha
  have h : inside (unionV A (side P A 1)) (verts P) := by
    rintro _ (ha|⟨x,hx,rfl⟩)
    · exact hi _ ha
    exact step_mem (hi _ hx) 1
  have he := card_diff h
  rw [cardList hp,card_union hd,step_side hp _ hn] at he
  unfold unfilled
  omega

theorem repeated_bound (hav : avoids c F) (hr : rep c G)
    (hp : longestCycle G (allV n) P) (hl : P.length+2=F.sum)
    (hk : 2*k+3∈F) (hmax : 2*k+3<F.sum) :
    2*card (roots G P)≤P.length ∧
    card (doubled G P)≤ k*(P.length-2*card (roots G P)) := by
  have hu := hp.1.1
  have h : ∀ x, roots G P x → ¬roots G P (step P x 1) := fun _ => spaced_roots hav hr hp hl
  have h1 := gap_card hp.1.2.1 (by omega) (root_inside G P) h
  have h2 := exits_card hp.1.2.1 (by omega) (root_inside G P) h (show 2*k≤P.length by omega)
  have h3 : inside (doubled G P) (exits P (roots G P) k) := by
    intro x hx
    have h' := double_forbidden hav hr hp.1 hl hx hk (by omega) hmax
    rw [Nat.add_sub_cancel] at h'
    exact ⟨doubled_root _ _ _ hx,h'⟩
  rw [show card (unfilled P (roots G P))=P.length-2*card (roots G P) by omega] at h2
  exact ⟨by omega,Nat.le_trans (cardMono h3) h2⟩

theorem cut_repeated (G : Graph n) (P : WalkList n) :
    size (bipart G (outside (verts P)) (verts P)) + card (doubled G P) ≤
    card (doubled G P)*card (outside (verts P))+card (roots G P) := by
  let Y := outside (verts P)
  let f := valence G Y
  have h1 := root_inside G P
  have h2 := doubled_root G P
  have h0 : mass (diff (verts P) (roots G P)) f ≤ card (diff (verts P) (roots G P))*0 := by
    apply mass_le
    intro x hx
    exact Nat.le_of_not_gt (fun h => hx.2 ⟨hx.1,h⟩)
  have h3 : mass (diff (roots G P) (doubled G P)) f ≤
      card (diff (roots G P) (doubled G P))*1 := by
    apply mass_le
    intro x hx
    exact Nat.le_of_not_gt (fun h => hx.2 ⟨hx.1.1,h⟩)
  have h4 : mass (doubled G P) f ≤ card (doubled G P)*card Y :=
    mass_le (fun _ _ => valence_le _ _ _)
  have he := mass_cut G (S:=verts P) (T:=Y) (fun _ h h' => h' h)
  rw [bipartFlip] at he
  change size (bipart G Y (verts P)) = mass (verts P) f at he
  rw [mass_diff _ h1,mass_diff _ h2] at he
  have := card_diff h2
  change size (bipart G Y (verts P)) + card (doubled G P) ≤ card (doubled G P)*card Y+_
  omega

end
end OddForest
