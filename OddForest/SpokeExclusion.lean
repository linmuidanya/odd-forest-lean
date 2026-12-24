import OddForest.RimCharge

/-! An exterior vertex seeing a successor avoids all the other successors and all second successors. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y u v : Fin n} {i j : Nat}


theorem successor_splice (hp : longestCycle G (allV n) P)
    (hx : x∉P) (hy : y∉P) (hu : contacts G (verts P) x u)
    (hv : contacts G (verts P) x v) (hne : u≠v)
    (ha : adj G y (step P u 1)) (hj : j≤1) :
    ¬adj G y (step P v (1+j)) := by
  intro hb
  have hl := hp.1.1
  have hd := hp.1.2.1
  have hxy : x≠y := fun he => nonconsecutive hp hx hu.1 hu.2 (he.symm ▸ ha)
  obtain ⟨i,hi,rfl⟩ := step_reaches hu.1 hv.1
  have hpos : 0<i := by apply Nat.pos_of_ne_zero;intro h;subst i;simp at hne
  have hi' : i+j<P.length := by
    apply Nat.lt_of_not_ge
    intro hh
    have hm := nonconsecutive hp hx hv.1 hv.2
    rw [step_add hd,show i+1=P.length by omega,step_round] at hm
    exact hm hu.2
  let Q := start P (step P u 1)
  let U := Q.take i
  let V := Q.drop (i+j)
  have hQ := openCycle (start_cycle hp.1 (step P u 1))
  have he : Q.Perm P := start_perm _ _
  have hU : U.length=i := by unfold U;rw [List.length_take,he.length_eq];omega
  have hV : V.length=P.length-(i+j) := by unfold V;rw [List.length_drop,he.length_eq]
  have hqp : pathOn G (allV n) Q := hQ.1
  have hu' : pathOn G (allV n) U := vinePrefix (Q:=Q.drop i)
    (by unfold U;rw [List.take_append_drop];exact hqp)
    (by intro hu;rw [hu] at hU;simp at hU;omega)
  have hv' : pathOn G (allV n) V := kpRight (A:=Q.take (i+j))
    (by unfold V;rw [List.take_append_drop];exact hqp)
    (by intro hv;rw [hv] at hV;simp at hV;omega)
  have hus : U.head?=some (step P u 1) := by
    unfold U Q
    rw [List.head?_eq_getElem?,List.getElem?_take,ite_eq_left hpos,
      ←List.head?_eq_getElem?,start_head (step_mem hu.1 1)]
  have hue : U.getLast?=some (step P u i) := by
    unfold U Q
    rw [List.getLast?_take,ite_eq_right (by omega),start_get_opt (step_mem hu.1 1) (by omega),
      step_add hd,show 1+(i-1)=i by omega]
    rfl
  have hvs : V.head?=some (step P (step P u i) (1+j)) := by
    unfold V Q
    rw [List.head?_drop,start_get_opt (step_mem hu.1 1) hi',step_add hd,step_add hd,
      show 1+(i+j)=i+(1+j) by omega]
  have hve : V.getLast?=some u := by
    unfold V Q
    rw [List.getLast?_drop,start_len,ite_eq_right (by omega),start_end (step_mem hu.1 1),
      step_inverse hd _ (by omega)]
  have hiU : inside (verts U) (verts P) := fun _ h => he.mem_iff.mp (List.mem_of_mem_take h)
  have hiV : inside (verts V) (verts P) := fun _ h => he.mem_iff.mp (List.mem_of_mem_drop h)
  have ha' : apart (verts U) (verts V) := by
    intro t hu hv
    have hn : (Q.take i++Q.drop i).Nodup := by rw [List.take_append_drop];exact hqp.2.1
    have hv₁ : t∈(Q.drop i).drop j := by rw [List.drop_drop];exact hv
    exact (List.nodup_append.mp hn).2.2 _ hu _ (List.mem_of_mem_drop hv₁) rfl
  have h₁ := pathPrepend (pathReverse hv') (by rw [List.head?_reverse,hve]) hu.2 trivial
    (by simpa using (show x∉V from fun h => hx (hiV _ h)))
  have h₂ := kpJoin hu' h₁ hue rfl (adjSym hv.2) (by
    intro z hz hz'
    rcases List.mem_cons.mp hz' with rfl|hz'
    · exact hx (hiU _ hz)
    exact ha' z hz (List.mem_reverse.mp hz'))
  have h₃ := pathPrepend h₂ (x:=step P u 1) (by simp [List.head?_append,hus]) ha trivial (by
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hy (hiU _ h)
    rcases List.mem_cons.mp h with he|h
    · exact hxy he.symm
    exact hy (hiV _ (List.mem_reverse.mp h)))
  have hend : (y::(U++x::V.reverse)).getLast?=some (step P (step P u i) (1+j)) := by
    obtain ⟨L,hL⟩ := List.head?_eq_some_iff.mp hvs
    rw [hL,List.reverse_cons,←List.cons_append,←List.cons_append,←List.append_assoc,List.getLast?_append]
    rfl
  have := hp.2 _ (kpClose h₃ rfl hend (adjSym hb) (by simp;omega))
  simp at this
  omega


theorem no_next (hp : longestCycle G (allV n) P) (hx : x∉P) :
    apart (contacts G (verts P) x) (side P (contacts G (verts P) x) 1) := by
  rintro _ ha ⟨b,hb,rfl⟩
  exact nonconsecutive hp hx hb.1 hb.2 ha.2

theorem successor_small (hp : longestCycle G (allV n) P)
    (hx : x∉P) (hy : y∉P) (hu : contacts G (verts P) x u)
    (ha : adj G y (step P u 1)) :
    2*valence G (verts P) x+valence G (verts P) y≤P.length+1 := by
  let A := contacts G (verts P) x
  let B := contacts G (verts P) y
  let D := side P (without A u) 1
  let E := side P A 2
  have hl := hp.1.1
  have hn := hp.1.2.1
  have hd : apart D E := by
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,h⟩
    have he := step_inj hn (show 1≤P.length by omega)
      (show step P (step P w 1) 1=step P v 1 by rw [step_add hn];exact h)
    exact no_next hp hx v hv.1 ⟨w,hw,he⟩
  have hi : inside (unionV B (unionV D E)) (verts P) := by
    rintro _ (h|⟨v,hv,rfl⟩|⟨w,hw,rfl⟩)
    · exact h.1
    · exact step_mem hv.1.1 1
    exact step_mem hw.1 2
  have hh : apart B (unionV D E) := by
    rintro _ h (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · exact successor_splice hp hx hy hu hv.1 hv.2.symm ha (j:=0) (by decide) h.2
    by_cases hne : u=v
    · subst v
      have := nonconsecutive hp hy (step_mem hu.1 1) ha
      rw [step_add hn] at this
      exact this h.2
    exact successor_splice hp hx hy hu hv hne ha (j:=1) (by decide) h.2
  have h₀ := cardMono hi
  rw [card_union hh,card_union hd,cardList hn] at h₀
  have h₁ : card D=card (without A u) := step_side hn _ (by omega)
  have h₂ : card E=card A := step_side hn _ (by omega)
  have h₃ : card (without A u)+1=card A := removeOneCard hu
  change 2*card A+card B≤_
  omega

def reserveSide (G : Graph n) (P : WalkList n) (x : Fin n) :=
  diff (verts P) (side P (contacts G (verts P) x) 1)

theorem TopSpoke.reserve_card (ht : TopSpoke G P x) :
    P.length=valence G (verts P) x+card (reserveSide G P x) := by
  have hc := card_diff ht.ends.forward.included
  rw [ht.ends.forward.order,ht.ends.forward.count] at hc
  exact hc

theorem TopSpoke.reserve_degree (ht : TopSpoke G P x) (hy : y∉P)
    (hh : P.length+1<2*valence G (verts P) x+valence G (verts P) y) :
    valence G (reserveSide G P x) y=valence G (verts P) y := by
  apply congrArg card
  funext v
  apply propext
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨hv,ha⟩
  refine ⟨⟨hv,?_⟩,ha⟩
  rintro ⟨u,hu,rfl⟩
  exact Nat.not_le_of_gt hh (successor_small ht.longest ht.external hy hu ha)

end
end OddForest
