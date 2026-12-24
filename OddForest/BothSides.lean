import OddForest.SpokeExclusion

/-! With a maximum alternating contact set, high rows avoid the complementary side in either orientation. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y u v : Fin n} {I J A : VSet n} {p : Nat}


theorem reverse_cycle (h : cycleOn G (allV n) P) : cycleOn G (allV n) P.reverse := by
  obtain ⟨hp,hh⟩ := openCycle h
  exact kpClose (pathReverse hp) (List.head?_reverse.trans (List.getLast?_eq_some_getLast hp.1))
    (List.getLast?_reverse.trans (List.head?_eq_some_head hp.1))
    (adjSym (hh _ _ (List.head?_eq_some_head hp.1) (List.getLast?_eq_some_getLast hp.1)))
    (by rw [List.length_reverse];exact h.1)

theorem reverse_step (h : P.Nodup) (hx : x∈P) :
    step P.reverse x 1 = step P x (P.length-1) := by
  have hi := List.idxOf_lt_length_iff.mpr hx
  have hr : P.reverse.Nodup := (List.reverse_perm P).symm.nodup h
  have hi' := List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hx)
  have hv : P.reverse.idxOf x=P.length-1-P.idxOf x := by
    have ht : P.length-1-P.idxOf x<P.reverse.length := by rw [List.length_reverse];omega
    have he := hr.idxOf_getElem _ ht
    simp only [List.getElem_reverse,show P.length-1-(P.length-1-P.idxOf x)=P.idxOf x by omega,
        List.getElem_idxOf hi] at he
    exact he
  rw [step_get (List.mem_reverse.mpr hx),List.getElem_reverse,step_get hx]
  congr 1
  rw [List.length_reverse,hv]
  by_cases hh : P.idxOf x=0
  · rw [hh,show P.length-1-0+1=P.length by omega,Nat.mod_self,
      Nat.zero_add,Nat.mod_eq_of_lt (show P.length-1<P.length by omega)]
    omega
  rw [Nat.mod_eq_of_lt (show P.length-1-P.idxOf x+1<P.length by omega),
    Nat.mod_eq_sub_mod (show P.idxOf x+(P.length-1) ≥ P.length by omega),
    Nat.mod_eq_of_lt (show P.idxOf x+(P.length-1)-P.length<P.length by omega)]
  omega

theorem TopSpoke.reverse (ht : TopSpoke G P x) : TopSpoke G P.reverse x :=
  ⟨⟨reverse_cycle ht.longest.1,fun Q h => by rw [List.length_reverse];exact ht.longest.2 Q h⟩,
    by simpa using ht.external,fun Q h he z hz => by
      have he' : verts P.reverse=verts P := by funext w;exact propext List.mem_reverse
      rw [he']
      exact ht.best Q h (he.trans List.length_reverse) z hz⟩

theorem TopSpoke.either_side (ht : TopSpoke G P x) (hy : y∉P)
    (hh : P.length+1<2*valence G (verts P) x+valence G (verts P) y)
    (hu : contacts G (verts P) y u) :
    ¬side P (contacts G (verts P) x) 1 u ∧
      ¬side P (contacts G (verts P) x) (P.length-1) u := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact Nat.not_le_of_gt hh (successor_small ht.longest ht.external hy hv hu.2)
  rintro ⟨v,hv,rfl⟩
  have he : verts P.reverse=verts P := by funext w;exact propext List.mem_reverse
  have hr := successor_small ht.reverse.longest ht.reverse.external (y:=y) (u:=v)
    (by simpa using hy) (by rw [he];exact hv) (by rw [reverse_step ht.longest.1.2.1 hv.1];exact hu.2)
  rw [he,List.length_reverse] at hr
  omega

theorem half_cover (hp : P.Nodup) (hl : 3≤P.length) (hi : inside A (verts P))
    (hd : apart A (side P A 1)) (hh : P.length≤2*card A+1)
    (hu : u∈P) (ha : ¬A u) :
    side P A 1 u ∨ side P A (P.length-1) u := by
  let M := unionV A (side P A 1)
  have he : card M=card A+card A := by unfold M;rw [card_union hd,step_side hp _ (by omega)]
  have hm : inside M (verts P) := by
    rintro _ (h|⟨x,hx,rfl⟩)
    · exact hi _ h
    exact step_mem (hi _ hx) 1
  have hlen := card_diff hm
  rw [cardList hp] at hlen
  by_cases hh' : M u
  · exact .inl (hh'.resolve_left ha)
  have hnext : M (step P u 1) := by
    apply Classical.byContradiction
    intro h
    have hm₀ : diff (verts P) M u := ⟨hu,hh'⟩
    have := removeOneCard hm₀
    have := removeOneCard (X:=without (diff (verts P) M) u) (x:=step P u 1)
      ⟨⟨step_mem hu _,h⟩,(step_ne hp hu (i:=1) (by omega) (by omega)).symm⟩
    omega
  right
  rcases hnext with h|⟨v,hv,h⟩
  · exact ⟨_,h,step_inverse hp _ (by omega)⟩
  exact False.elim (ha ((step_inj hp (by omega) h) ▸ hv))

theorem TopSpoke.confined (ht : TopSpoke G P x) (hy : y∉P)
    (hk : P.length≤2*valence G (verts P) x+1)
    (hh : P.length+1<2*valence G (verts P) x+valence G (verts P) y) :
    inside (contacts G (verts P) y) (contacts G (verts P) x) := by
  intro u hu
  apply Classical.byContradiction
  intro ha
  have h := ht.either_side hy hh hu
  have he := half_cover ht.longest.1.2.1 ht.longest.1.1 (fun _ h => h.1)
    (no_next ht.longest ht.external) hk hu.1 ha
  exact he.elim h.1 h.2


def peers (G : Graph n) (P : WalkList n) (x : Fin n) :=
  diff (verts P) (contacts G (verts P) x)

theorem TopSpoke.peers_card (ht : TopSpoke G P x) :
    P.length=valence G (verts P) x + card (peers G P x) := by
  have h := card_diff (A:=verts P) (B:=contacts G (verts P) x) (fun _ h => h.1)
  rw [cardList ht.longest.1.2.1] at h
  exact h

theorem TopSpoke.peers_edges (ht : TopSpoke G P x)
    (hk : P.length≤2*valence G (verts P) x+1) :
    countIn G (peers G P x)+2*valence G (verts P) x ≤ P.length := by
  let A := contacts G (verts P) x
  let I := side P A 1
  let J := side P A (P.length-1)
  let D := peers G P x
  have h₀ := ht.peers_card
  have h₁ : inside I D := fun z hz => ⟨ht.ends.forward.included _ hz,
    fun h => no_next ht.longest ht.external _ h hz⟩
  have h₂ : inside J D := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨step_mem hv.1 _,?_⟩
    intro hz
    have hh := nonconsecutive ht.longest ht.external hz.1 hz.2
    rw [step_add ht.longest.1.2.1, show P.length-1+1=P.length by
      have := ht.longest.1.1;omega,step_round] at hh
    exact hh hv.2
  have hi := card_diff h₁
  have hj := card_diff h₂
  have hip : card I=valence G (verts P) x := ht.ends.forward.count
  have hjp : card J=valence G (verts P) x := ht.ends.backward.count
  change P.length=valence G (verts P) x + card D at h₀
  have hq : quiet G (diff D (diff D I)) := by
    intro v hv w hw ha
    exact ht.ends.forward.quiet v (Classical.byContradiction fun hh => hv.2 ⟨hv.1,hh⟩)
      w (Classical.byContradiction fun hh => hw.2 ⟨hw.1,hh⟩) ha
  have hmax : ∀ z, diff D I z → valence G D z≤1 := by
    intro z hz
    have h : J z := (half_cover ht.longest.1.2.1 ht.longest.1.1
        (fun _ h => h.1) (no_next ht.longest ht.external) hk hz.1.1 hz.1.2).resolve_left hz.2
    have hi : inside (contacts G D z) (diff D J) :=
      fun w hw => ⟨hw.1,fun hj => ht.ends.backward.quiet _ h _ hj hw.2⟩
    have := cardMono hi
    change card (contacts G D z)≤1
    omega
  have h := covered_edges (S:=D) (A:=diff D I) (fun _ h => h.1) hq hmax
  rw [Nat.mul_one] at h
  change countIn G D+_≤_
  omega

end
end OddForest
