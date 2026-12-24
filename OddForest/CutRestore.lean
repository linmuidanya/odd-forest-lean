import OddForest.DropBudget
import OddForest.Rim

/-! A complete cut of sizes a and a+1 recovers the whole path despite one forbidden color. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a b : Nat} {A U : VSet n} {x y z : Fin n} {R : List Nat}


theorem cover_loss (G : Graph n) (A : VSet n) :
    size G ≤ countIn G (outside A) + cover (card A) n := by
  have h₀ := cardOutside A
  have h₁ := countIn_bound G A
  have h₂ := bipartMax G (X:=outside A) (Y:=A) (fun _ h h' => h h')
  have h₃ := cover_count (by omega : card A≤n)
  have h₄ := twiceChoose (card A)
  have h₅ := twiceChoose (card A+1)
  have h₆ := congrArg (fun k => k*card A) h₀
  have h₇ := cut_parts G A
  grind

theorem cut_drop (hA : card A=a) (hU : card U=a+1) (hh : apart U A)
    (hd : ∀ v, U v → valence G (outside A) v≤b-a) :
    size G ≤ countIn G (diff (outside A) U) + dropCost n b a := by
  have hi : inside U (outside A) := fun v hv => hh v hv
  have h₁ := cover_loss G A
  have h₂ := split_pairs G hi
  rw [mass_cut G (fun _ h h' => h'.2 h)] at h₂
  have h₃ := degree_total G U
  have h₄ := mass_le hd
  rw [mass_add (fun v _ => valence_add G hi v),hU] at h₄
  rw [hA] at h₁
  unfold dropCost
  omega

theorem start_chain {a : Nat} {U A : VSet n} {x y : Fin n} (hA : card A=a+1) (hU : card U=a+2) (hh : apart U A)
    (hx : U x) (hy : A y) (had : adj G x y)
    (hcross : ∀ v, U v → v≠x → ∀ w, A w → adj G v w) :
    ∃ Q, pathOn G (unionV U A) Q ∧ Q.head?=some x ∧ Q.length=2*(a+1)+1 := by
  have h₁ := removeOneCard hx
  have h₂ := removeOneCard hy
  have hxy := adjNe had
  have hsub : inside (unionV (without U x) (without A y)) (unionV U A) :=
    fun _ h => h.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have hno : ∀ z, unionV (without U x) (without A y) z → x≠z ∧ y≠z := by
    rintro z (h|h)
    · exact ⟨h.2.symm,fun he => hh _ h.1 (he ▸ hy)⟩
    exact ⟨fun he => hh _ hx (he.symm ▸ h.1),h.2.symm⟩
  obtain ⟨z,hz⟩ := cardPos (S:=without U x) (by omega)
  have htail : ∃ P, pathOn G (unionV (without U x) (without A y)) P ∧ P.head?=some z ∧
      P.length=2*a+1 := by
    cases a with
    | zero => exact ⟨[z],pathSingleton G (.inl hz),rfl,rfl⟩
    | succ a =>
      obtain ⟨w,hw⟩ := cardPos (S:=without A y) (by omega)
      exact start_chain (a:=a) (A:=without A y) (U:=without U x) (by omega) (by omega)
        (fun _ h h' => hh _ h.1 h'.1) hz hw (hcross _ hz.1 hz.2 w hw.1)
        (fun _ h _ _ h' => hcross _ h.1 h.2 _ h'.1)
  obtain ⟨P,hp,he,hl⟩ := htail
  have hno' (v : Fin n) (hv : v∈P) := hno v (hp.2.2.1 _ hv)
  have hy' := pathPrepend (path_widen hp hsub) he (adjSym (hcross _ hz.1 hz.2 y hy))
    (.inr hy) (fun h => (hno' y h).2 rfl)
  exact ⟨x::y::P,pathPrepend hy' rfl had (.inl hx)
    (by simp [hxy,show x∉P from fun h => (hno' x h).1 rfl]),rfl,by simp [hl];omega⟩
termination_by a

theorem cut_path (hr : rainbow c G) (hA : card A=a) (hU : card U=a+1)
    (ha : 2≤a) (hh : apart U A) (hcross : ∀ v, U v → ∀ w, A w → adj G v w)
    (i : Nat) : ∃ P, pathOn (EvenForest.discard c G [i]) (unionV U A) P ∧ P.length=2*a+1 := by
  let D := EvenForest.discard c G [i]
  have hex : ∃ u, U u ∧ ∀ v, U v → v≠u → ∀ w, A w → adj D v w := by
    by_cases he : ∃ u w e, U u ∧ A w ∧ e∈edgeBetween u w ∧ G e ∧ c e=i
    · obtain ⟨u,w,e,hu,hw,huw,hg,hc⟩ := he
      refine ⟨u,hu,?_⟩
      intro v hv hne z hz
      obtain ⟨f,hvz,hf⟩ := hcross _ hv _ hz
      refine ⟨f,hvz,hf,?_⟩
      intro hi
      obtain rfl := repInject hr hg hf (hc.trans (List.mem_singleton.mp hi).symm)
      have := pairVertices huw
      have := pairVertices hvz
      have : v≠w := fun h => hh _ hv (h.symm ▸ hw)
      grind
    obtain ⟨u,hu⟩ := cardPos (S:=U) (by omega)
    refine ⟨u,hu,?_⟩
    intro v hv _ w hw
    obtain ⟨e,he',hg⟩ := hcross _ hv _ hw
    exact ⟨e,he',hg,fun hi => he ⟨v,w,e,hv,hw,he',hg,List.mem_singleton.mp hi⟩⟩
  obtain ⟨u,hu,hother⟩ := hex
  have hdeg : card A ≤ valence G A u :=
    cardMono (T:=contacts G A u) (fun v hv => ⟨hv,hcross u hu v hv⟩)
  have hh' := available_after_one hr A u i
  obtain ⟨w,hw,huw⟩ := cardPos (S:=contacts D A u)
    (show 0<valence (EvenForest.discard c G [i]) A u by omega)
  obtain ⟨Q,hq,_,hlen⟩ := start_chain (a:=a-1) (by omega) (by omega) hh hu hw huw hother
  exact ⟨Q,hq,by omega⟩


def ForbidsCut (G : Graph n) (a b : Nat) :=
  ∀ A U : VSet n, card A=a → card U=a+1 → apart U A →
    (∀ v, U v → deg G v≤b) → (∀ v, U v → ∀ w, A w → adj G v w) → False

theorem forbids_cut (hf : IsOddLinearForest F) (h3 : 3∉F)
    (hq : 3≤F.length) (hn : F.sum≤n) (ha : 2≤a) (hperm : ((2*a+1)::R).Perm F)
    (hav : avoids c F) (hr : rep c G) (he : size G=forcing F n)
    (hpred : antiRamsey (n-(2*a+1)) R = target R (n-(2*a+1))) :
    ForbidsCut G a (hubs F) := by
  intro A U hA hU hh hdeg hc
  let S := diff (outside A) U
  have hd : ∀ v, U v → valence G (outside A) v≤hubs F-a := by
    intro v hv
    have ht : card A≤valence G A v :=
      cardMono (S:=A) (T:=contacts G A v) (fun x hx => ⟨hx,hc v hv x hx⟩)
    have := hdeg _ hv
    have := valence_partition G A v
    omega
  have hs := cut_drop hA hU hh hd
  have hsize := card_diff (A:=outside A) (B:=U) (fun v hv => hh _ hv)
  have hsize' := cardOutside A
  have hm : card S=n-(2*a+1) := by unfold S;omega
  have hsum := hperm.sum_nat
  rw [List.sum_cons] at hsum
  have hb := drop_budget (n:=n) hf h3 hq hperm (m:=n-(2*a+1)) (by omega) (by omega)
  unfold forcing at he hb
  have hau : antiRamsey (card S) R<countIn G S := by
    rw [hm,hpred]
    unfold S
    omega
  apply restore_component hperm hav hr.1 hau
  intro V hi _ i
  obtain ⟨Q,hQ,hL⟩ := cut_path hr.1 hA hU ha hh hc i
  have hx : inside (verts Q) (outside S) := fun x hx hxs =>
    (hQ.2.2.1 _ hx).elim (fun h => hxs.2 h) (fun h => hxs.1 h)
  refine ⟨Q,⟨hQ.1,hQ.2.1,fun x h hs' => hx x h (hi x hs'),fun e he => (hQ.2.2.2 _ he).1⟩,hL,?_⟩
  exact fun e he => ⟨fun hs' => hx _ (pathEnds he _ (.inl rfl)) hs'.1,
    fun hi' => (hQ.2.2.2 _ he).2 (by simp [hi'])⟩

theorem take_card (h : a≤card U) : ∃ A, inside A U ∧ card A=a := by
  refine ⟨verts ((vertices U).take a),fun _ h => vertexMem.mp (List.mem_of_mem_take h),?_⟩
  rw [cardList (show ((vertices U).take a).Nodup from (distinctVertices U).take),List.length_take]
  change min a (card U)=a
  omega

def fullNeighbors (G : Graph n) (U A : VSet n) : VSet n :=
  fun w => A w ∧ ∀ v, U v → adj G v w


theorem common_count {r : Nat} {U : VSet n} (hh : ∀ v, U v → card A ≤ valence G A v+r) :
    card A ≤ card (fullNeighbors G U A)+card U*r := by
  by_cases hd : 0<card U
  · obtain ⟨v,hv⟩ := cardPos hd
    have hi := common_count (U:=without U v) (fun w hw => hh w hw.1)
    let B := fullNeighbors G (without U v) A
    have h₁ := card_diff (A:=B) (B:=fullNeighbors G U A) (fun _ h => ⟨h.1,fun _ hh => h.2 _ hh.1⟩)
    have h₂ : inside (diff B (fullNeighbors G U A)) (diff A (contacts G A v)) := by
      intro w hw
      refine ⟨hw.1.1,fun h => hw.2 ⟨hw.1.1,?_⟩⟩
      intro u hu
      by_cases he : u=v
      · subst u;exact h.2
      exact hw.1.2 _ ⟨hu,he⟩
    have h₃ := cardMono h₂
    have h₄ := card_diff (A:=A) (B:=contacts G A v) (fun _ h => h.1)
    have h₅ : card A≤card (contacts G A v)+r := hh v hv
    rw [←removeOneCard hv,Nat.succ_mul]
    unfold B at h₁ h₃
    omega
  have : inside A (fullNeighbors G U A) :=
    fun _ h => ⟨h,fun _ hv => False.elim (hd (by have := removeOneCard hv;omega))⟩
  exact Nat.le_trans (cardMono this) (Nat.le_add_right _ _)
termination_by card U
decreasing_by have := removeOneCard hv;omega

theorem ForbidsCut.sparse (h : ForbidsCut G a b) (hh : apart U A)
    (hd : ∀ v, U v → deg G v≤b) {r : Nat}
    (hv : ∀ v, U v → card A≤valence G A v+r) (hm : a+(a+1)*r≤card A) :
    card U≤a := by
  apply Nat.le_of_not_gt
  intro hu
  obtain ⟨Y,hy,hc⟩ := take_card (a:=a+1) hu
  have hl := common_count (U:=Y) (fun v hv' => hv v (hy _ hv'))
  rw [hc] at hl
  obtain ⟨D,hi,hs⟩ := take_card (by omega : a≤card (fullNeighbors G Y A))
  exact h D Y hs hc (fun _ hv' hw => hh _ (hy _ hv') (hi _ hw).1)
    (fun _ h' => hd _ (hy _ h')) (fun _ h' _ hw => (hi _ hw).2 _ h')

end
end OddForest
