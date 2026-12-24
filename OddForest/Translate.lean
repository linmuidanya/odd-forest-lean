import OddForest.Spacing

/-! Counting gaps on a cyclic order by disjoint translates, including the two changes of exclusive label. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a b x y : Fin n} {i j z r : Nat} {A B U L : VSet n}


theorem translated_bound (hp : P.Nodup) (hc : z<P.length) (hz : 0<z)
    (hu : inside U (verts P)) (hl : inside L U)
    (hq : separated P U U 1) (hs : separated P L U z) :
    2*card U+(z-1)*card L ≤ P.length := by
  have hr : ∀ i : Nat, 1≤i → i≤z →
      ∃ T : VSet n, card T=2*card U+(i-1)*card L ∧
        ∀ a, T a → ∃ b, U b ∧ ∃ j, j≤i ∧ step P b j=a := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi' hi
      by_cases hzero : i=0
      · subst i
        let V := imageOf U (fun b => step P b 1)
        have h : apart U V := by
          rintro x hx ⟨b,hb,rfl⟩
          exact hq b hb 1 (by decide) (by decide) hx
        have hV : card V=card U := card_image _ (fun _ _ _ _ => step_inj hp (by omega))
        refine ⟨unionV U V,?_,?_⟩
        · rw [card_union h,hV];simp;omega
        intro x hx
        rcases hx with h|⟨b,hb,he⟩
        · exact ⟨x,h,0,by decide,by simp⟩
        exact ⟨b,hb,1,by decide,he⟩
      obtain ⟨T,hT,hT'⟩ := ih (by omega) (by omega)
      let V := imageOf L (fun b => step P b (i+1))
      have hV : card V = card L := card_image _ (fun _ _ _ _ => step_inj hp (by omega))
      have h : apart T V := by
        rintro x hx ⟨b,hb,rfl⟩
        obtain ⟨a,ha,j,hj,he⟩ := hT' _ hx
        have hba : step P b (i+1-j)=a := step_inj hp (i:=j) (by omega)
          (by rw [step_add hp,show i+1-j+j=i+1 by omega,he])
        exact hs b hb _ (by omega : 0<i+1-j) (by omega) (hba.symm ▸ ha)
      refine ⟨unionV T V,?_,?_⟩
      · rw [card_union h,hT,hV]
        have he := congrArg (· * card L) (show i-1+1=i by omega)
        rw [Nat.add_mul,Nat.one_mul] at he
        simp only [Nat.add_sub_cancel]
        omega
      intro x hx
      rcases hx with hx|⟨b,hb,he⟩
      · obtain ⟨a,ha,j,hj,he⟩ := hT' _ hx
        exact ⟨a,ha,j,by omega,he⟩
      exact ⟨b,hl _ hb,_,Nat.le_refl _,he⟩
  obtain ⟨T,ht,ht'⟩ := hr z hz (Nat.le_refl _)
  rw [←ht,←cardList hp]
  apply cardMono
  intro x hx
  obtain ⟨a,ha,j,_,rfl⟩ := ht' x hx
  exact step_mem (hu a ha) _

def gap (P : WalkList n) (U : VSet n) (z : Nat) : VSet n :=
  fun x => U x ∧ ∀ i, 0<i → i≤z → ¬U (step P x i)

theorem exclusive_gap (hp : P.Nodup) (ha : inside A (verts P)) (hb : inside B (verts P))
    (hs : separated P A B z) (h₁ : A x) (h₂ : ¬B x) (hy : B y) :
    ∃ v, gap P (unionV A B) z v ∧ A v ∧ ¬B v := by
  obtain ⟨j,_,hj⟩ := step_reaches (ha _ h₁) (hb _ hy)
  have hd : B (step P x j) := hj.symm ▸ hy
  clear hj
  induction j using Nat.strongRecOn generalizing x with
  | ind j ih =>
    have hj : 0<j := by apply Nat.pos_of_ne_zero;intro h;subst j;simp [h₂] at hd
    have hlt : z<j := Nat.lt_of_not_ge (fun h => hs _ h₁ j hj h hd)
    by_cases hx : gap P (unionV A B) z x
    · exact ⟨x,hx,h₁,h₂⟩
    have hex : ∃ i, 0<i ∧ i≤z ∧ unionV A B (step P x i) := by
      apply Classical.byContradiction
      intro h
      exact hx ⟨Or.inl h₁,fun i hi hi' u => h ⟨i,hi,hi',u⟩⟩
    obtain ⟨i,hi,hiz,hu⟩ := hex
    have hnb := hs _ h₁ i hi hiz
    have ha' : A (step P x i) := Or.resolve_right hu hnb
    exact ih (j-i) (by omega) ha' hnb (by omega) (by rw [step_add hp,show i+(j-i)=j by omega];exact hd)

theorem card_union_meet (A B : VSet n) :
    card (unionV A B)+card (meet A B)=card A+card B := by
  have h : unionV A B = unionV (diff A B) B := by funext x;unfold unionV diff;grind
  have ha := card_meet A B
  rw [h,card_union (show apart (diff A B) B from fun _ h h' => h.2 h')]
  omega

theorem Spacing.count (h : Spacing P A B z) :
    2*card (unionV A B)+(z-1)*card (gap P (unionV A B) z) ≤ P.length :=
  translated_bound h.distinct h.range h.pos (fun x h' => Or.elim h' (h.left x) (h.right x))
    (fun _ h' => h'.1) h.quiet (fun _ h' => h'.2)

theorem Spacing.shared (h : Spacing P A B z) :
    inside (meet A B) (gap P (unionV A B) z) := by
  intro x hx
  exact ⟨Or.inl hx.1,fun i hi h' hy =>
    Or.elim hy (h.backward _ hx.2 i hi h') (h.forward _ hx.1 i hi h')⟩

theorem Spacing.edge (h : Spacing P A B 2) :
    2*card A+card B≤P.length ∧ 2*card B+card A≤P.length := by
  have := h.count
  have := cardMono h.shared
  have := card_union_meet A B
  have := cardMono (S:=meet A B) (T:=A) (fun _ h => h.1)
  have := cardMono (S:=meet A B) (T:=B) (fun _ h => h.2)
  omega

theorem Spacing.long (h : Spacing P A B z) (hz : 3≤z)
    (ha : r≤card A) (hb : r≤card B) :
    r*(z+1)≤P.length ∨ 4*r+2*(z-1)≤P.length := by
  let D := gap P (unionV A B) z
  let I := meet A B
  have ht : 2*card (unionV A B)+(z-1)*card D ≤ P.length := h.count
  have hi : inside I D := h.shared
  have he : card (unionV A B)+card I=card A+card B := card_union_meet A B
  by_cases hm : r ≤ card I
  · have h' := Nat.mul_le_mul_left (z-1) (Nat.le_trans hm (cardMono hi))
    have := cardMono (S:=I) (T:=unionV A B) (fun _ h => Or.inl h.1)
    rw [show r*(z+1)=(z-1)*r+2*r by rw [Nat.mul_comm,show z+1=z-1+2 by omega,Nat.add_mul]]
    left;omega
  have hm' : card I < r := by omega
  have h1 := card_meet A B
  have h2 := card_meet B A
  rw [meet_comm B A] at h2
  change card A=card I+_ at h1
  change card B=card I+_ at h2
  obtain ⟨x,hx,hxb⟩ := cardPos (S:=diff A B) (by omega)
  obtain ⟨y,hy,hya⟩ := cardPos (S:=diff B A) (by omega)
  obtain ⟨v,hv,hv',hv''⟩ := exclusive_gap h.distinct h.left h.right h.forward hx hxb hy
  obtain ⟨u,hu,hu',hu''⟩ := exclusive_gap h.distinct h.right h.left h.backward hy hya hx
  rw [show unionV B A=unionV A B by funext x;unfold unionV;grind] at hu
  have hm : card I+2≤card D := by
    let J : VSet n := fun a => I a ∨ a=v
    have hj : card J=card I+1 := adjoin_card _ v (fun hh => hv'' hh.2)
    have hj' : ¬J u := by rintro (hh|rfl); exact hu'' hh.1;exact hu'' hv'
    have hd : inside (fun a => J a ∨ a=u) D := by
      rintro w ((hw|rfl)|rfl)
      · exact hi _ hw
      · exact hv
      · exact hu
    have := cardMono hd
    rw [adjoin_card J u hj',hj] at this
    omega
  have hm₁ := Nat.mul_le_mul_left (z-1) hm
  have hm₂ := Nat.mul_le_mul_right (card I) (show 2 ≤ z-1 by omega)
  rw [Nat.mul_add,Nat.mul_comm (z-1) 2] at hm₁
  right;omega

end
end OddForest
