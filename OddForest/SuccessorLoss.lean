import OddForest.Ends
import OddForest.Degrees

/-! Section 2, equal-order cycle exchanges and both surplus estimates. All bounds are doubled to avoid rounding. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x : Fin n} {A I J : VSet n} {k p d : Nat}


def side (P : WalkList n) (A : VSet n) (i : Nat) := imageOf A (fun x => step P x i)

structure EndSet (G : Graph n) (S I : VSet n) (k p : Nat) : Prop where
  order : card S=k
  count : card I=p
  included : inside I S
  quiet : OddForest.quiet G I
  pair : ∀ x, I x → ∀ y, I y → x≠y → valence G S x+valence G S y ≤ k

structure DoubleEnds (G : Graph n) (S I J : VSet n) (k p : Nat) : Prop where
  forward : EndSet G S I k p
  backward : EndSet G S J k p
  spaced : 2*p≤k
  overlap : ∀ x, meet I J x → valence G S x ≤ p

theorem step_side (hp : P.Nodup) (A : VSet n) {i : Nat} (hi : i≤P.length) :
    card (side P A i)=card A :=
  card_image A (fun _ _ _ _ h => step_inj hp hi h)

theorem makeEndSet (hp : cycleOn G (allV n) P) (ha : inside A (verts P))
    {i : Nat} (hi : i≤P.length)
    (hr : ∀ a, A a → ∀ b, A b → a≠b → ¬adj G (step P a i) (step P b i) ∧
      valence G (verts P) (step P a i)+valence G (verts P) (step P b i) ≤ P.length) :
    EndSet G (verts P) (side P A i) P.length (card A) := by
  refine ⟨cardList hp.2.1,step_side hp.2.1 A hi,?_,?_,?_⟩
  · rintro _ ⟨a,h,rfl⟩;exact step_mem (ha a h) i
  · rintro _ ⟨a,h,rfl⟩ _ ⟨b,hb,rfl⟩ he
    exact (hr a h b hb (fun he' => adjNe he (congrArg (fun t => step P t i) he'))).1 he
  rintro _ ⟨a,h,rfl⟩ _ ⟨b,hb,rfl⟩ hne
  exact (hr a h b hb (fun he => hne (congrArg (fun t => step P t i) he))).2

theorem TopSpoke.ends (ht : TopSpoke G P x) :
    DoubleEnds G (verts P)
      (side P (contacts G (verts P) x) 1)
      (side P (contacts G (verts P) x) (P.length-1)) P.length (valence G (verts P) x) := by
  have hp := ht.longest
  have hx := ht.external
  have hl := hp.1.1
  have hn := hp.1.2.1
  have ha : inside (contacts G (verts P) x) (verts P) := fun _ h => h.1
  refine ⟨makeEndSet hp.1 ha (by omega) (fun _ h _ h' hne =>
     successors hp hx h.1 h'.1 hne h.2 h'.2),
    makeEndSet hp.1 ha (by omega) (fun _ h _ h' hne =>
     predecessors hp hx h.1 h'.1 hne h.2 h'.2),
    spoke_bound hp hx,?_⟩
  rintro y ⟨⟨a,ha,he⟩,⟨b,hb,hf⟩⟩
  apply ht.changed (he ▸ step_mem ha.1 1)
  · rw [←he,step_inverse hn _ (show 1≤P.length by omega)]
    exact ha.2
  rw [←hf,step_add hn,show P.length-1+1=P.length by omega,step_round]
  exact hb.2

theorem EndSet.base (hi : EndSet G S I k p) (hp : 2 ≤ p) (hk : p<k) :
    p*(k-p-1)+2*missing G (diff S I) ≤ 2*missing G S := by
  have h1 := independent_loss hi.included hi.quiet (by rw [hi.count,hi.order];exact hk)
  have h2 := mass_pair hi.pair (by rw [hi.count];exact hp)
  rw [hi.count,hi.order] at h1
  rw [hi.count] at h2
  omega

theorem EndSet.omitted_lower (hi : EndSet G S I k p) (hk : 2≤k)
    (ha : inside A I) (hd : 2≤card A) :
    card A*(k-2) ≤ 2*mass A (omitted G S) := by
  have h1 := mass_pair (f:=valence G S) (d:=k)
    (fun x hx y hy => hi.pair x (ha x hx) y (ha y hy)) hd
  have h2 := omit_sum G (I:=A) (S:=S) (fun z hz => hi.included _ (ha _ hz))
  rw [hi.order] at h2
  have h3 : card A*(k-2)+card A*k = 2*(card A*(k-1)) := by
    have := Nat.sub_add_cancel hk;have := Nat.sub_add_cancel (by omega : 1 ≤ k);grind
  omega

theorem DoubleEnds.overlap_count (h : DoubleEnds G S I J k p) :
    card (meet I J)+card (diff I J)=p ∧ card (diff J I)=card (diff I J) := by
  have h1 := card_meet I J
  have h2 := card_meet J I
  rw [meet_comm J I] at h2
  rw [h.forward.count] at h1; rw [h.backward.count] at h2
  omega

theorem DoubleEnds.loss_first (h : DoubleEnds G S I J k p) (hp : 2≤p)
    (hd : card (diff I J)=d) :
    p*(k-p-1)+(p-max 2 d)*(k-2*p)+2*missing G (diff S I) ≤ 2*missing G S := by
  have hk := h.spaced
  have hc := h.overlap_count.1
  have hl := independent_loss h.forward.included h.forward.quiet
    (by rw [h.forward.count,h.forward.order];omega)
  rw [h.forward.count,h.forward.order,mass_meet I J] at hl
  have hm := mass_le h.overlap
  by_cases hh : 2≤d
  · have ha := mass_pair (A:=diff I J) (f:=valence G S) (d:=k)
      (fun x hx y hy => h.forward.pair x hx.1 y hy.1) (by omega)
    have he : (p-max 2 d)*(k-2*p)+2*(card (meet I J)*p)+card (diff I J)*k=p*k := by
      rw [show p-max 2 d=card (meet I J) by omega]
      have := Nat.sub_add_cancel hk;grind
    omega
  have ha := mass_le (A:=diff I J) (d:=k-p) (f:=valence G S) (by
    intro x hx
    have he := valence_quiet h.forward.included h.forward.quiet hx.1
    have hc := card_diff h.forward.included
    rw [h.forward.count,h.forward.order] at hc
    omega)
  have he : (p-max 2 d)*(k-2*p)+2*(card (meet I J)*p)+2*(card (diff I J)*(k-p))+
      2*(1-d)*(k-2*p) = p*k := by
    rw [show p-max 2 d=p-2 by omega]
    have := Nat.sub_add_cancel hk
    have := Nat.sub_add_cancel (by omega : p≤k)
    have := Nat.sub_add_cancel (by omega : d≤1)
    have := Nat.sub_add_cancel hp
    grind
  omega

theorem DoubleEnds.loss_second (h : DoubleEnds G S I J k p) (hp : 2≤p)
    (hd : card (diff I J)=d) (hd' : 2≤d) :
    p*(k-p-1)+d*(p-1)+mass (diff S (unionV I J)) (omitted G S) ≤ 2*missing G S := by
  have hk := h.spaced
  obtain ⟨hc,hc'⟩ := h.overlap_count
  have ha := h.forward.omitted_lower (by omega) (A:=diff I J) (fun _ h => h.1) (by omega)
  have hb := h.backward.omitted_lower (by omega) (A:=diff J I) (fun _ h => h.1) (by omega)
  rw [hd] at ha
  rw [hc',hd] at hb
  have hm := mass_le h.overlap
  have hi : inside (unionV I J) S := fun x hx => hx.elim (h.forward.included x) (h.backward.included x)
  have hu := omit_sum G (I:=meet I J) (S:=S) (fun z hz => h.forward.included _ hz.1)
  rw [h.forward.order] at hu
  have heq : p*(k-p-1)+d*(p-1)+card (meet I J)*p =
      card (meet I J)*(k-1)+d*(k-2) := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ k-p)
    have := Nat.sub_add_cancel (by omega : p ≤ k)
    have := Nat.sub_add_cancel (by omega : 1 ≤ p)
    have := Nat.sub_add_cancel (by omega : 2 ≤ k)
    have := Nat.sub_add_cancel (by omega : 1 ≤ k)
    grind
  have he : unionV I J=unionV I (diff J I) := by funext x;unfold unionV diff;grind
  have hu' : mass (unionV I J) (omitted G S) = mass I (omitted G S)+mass (diff J I) (omitted G S) :=
    he ▸ mass_union _ (show apart I (diff J I) from fun _ h h' => h'.2 h)
  have ht := omit_total G S
  rw [mass_diff _ hi,hu',mass_meet I J] at ht
  omega

theorem DoubleEnds.basic (h : DoubleEnds G S I J k p) (hp : 2≤p) :
    p*(k-p-1) ≤ 2*missing G S := by
  have := h.spaced
  have := h.forward.base hp (by omega)
  omega

end
end OddForest
