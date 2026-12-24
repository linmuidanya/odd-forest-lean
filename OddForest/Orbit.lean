import OddForest.TripleCycle
import EvenForest.CycleStars

/-! Oriented cycles. The map step P x i advances i positions in the cyclic order, fixing points outside the cycle. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {i j : Nat}


def step (P : WalkList n) (x : Fin n) (i : Nat) : Fin n :=
  if hx : x ∈ P then
    P[(P.idxOf x+i)%P.length]'(Nat.mod_lt _
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.mpr hx)))
  else x

theorem step_get (hx : x ∈ P) (i : Nat) :
    step P x i = P[(P.idxOf x+i)%P.length]'(Nat.mod_lt _
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.mpr hx))) := by
  simp [step,hx]

theorem step_mem (hx : x ∈ P) (i : Nat) : step P x i ∈ P := by
  rw [step_get hx]
  exact List.getElem_mem _

theorem step_idx (hp : P.Nodup) (hx : x ∈ P) (i : Nat) :
    P.idxOf (step P x i) = (P.idxOf x+i)%P.length := by
  rw [step_get hx,hp.idxOf_getElem]

@[simp] theorem step_zero (P : WalkList n) (x : Fin n) : step P x 0=x := by
  by_cases h : x ∈ P
  · have hlt := List.idxOf_lt_length_iff.mpr h
    simp [step,h,Nat.mod_eq_of_lt hlt,List.getElem_idxOf]
  simp [step,h]

theorem step_add (hp : P.Nodup) (x : Fin n) (i j : Nat) :
    step P (step P x i) j = step P x (i+j) := by
  by_cases hx : x∈P
  · rw [step_get (step_mem hx i),step_get hx (i+j)]
    congr 1
    rw [step_idx hp hx,Nat.mod_add_mod,Nat.add_assoc]
  simp [step,hx]

@[simp] theorem step_period (P : WalkList n) (x : Fin n) (i : Nat) :
    step P x (i+P.length)=step P x i := by
  by_cases hx : x∈P
  · rw [step_get hx,step_get hx];congr 1
    rw [←Nat.add_assoc,Nat.add_mod_right]
  simp [step,hx]

@[simp] theorem step_round (P : WalkList n) (x : Fin n) : step P x P.length = x := by
  simpa using step_period P x 0

theorem step_inverse (hp : P.Nodup) (x : Fin n) (hi : i≤P.length) :
    step P (step P x i) (P.length-i)=x := by
  rw [step_add hp,Nat.add_sub_of_le hi,step_round]

theorem step_inj (hp : P.Nodup) (hi : i≤P.length)
    (h : step P x i = step P y i) : x=y := by
  have := congrArg (fun z => step P z (P.length-i)) h
  simpa only [step_inverse hp _ hi] using this

theorem step_distinct (hp : P.Nodup) (hx : x∈P) (hi : i<j) (hj : j<P.length) :
    step P x i ≠ step P x j := by
  intro h
  have h' := congrArg (fun y => P.idxOf y) h
  simp only [step_idx hp hx] at h'
  have hlt := List.idxOf_lt_length_iff.mpr hx
  by_cases h1 : P.idxOf x+i < P.length
  · rw [Nat.mod_eq_of_lt h1] at h'
    by_cases h2 : P.idxOf x+j<P.length
    · rw [Nat.mod_eq_of_lt h2] at h'
      omega
    rw [Nat.mod_eq_sub_mod (by omega : P.idxOf x+j≥P.length),
        Nat.mod_eq_of_lt (by omega : P.idxOf x+j-P.length < P.length)] at h'
    omega
  rw [Nat.mod_eq_sub_mod (by omega : P.idxOf x+i≥P.length),
      Nat.mod_eq_sub_mod (by omega : P.idxOf x+j≥P.length),
      Nat.mod_eq_of_lt (by omega : P.idxOf x+i-P.length < P.length),
      Nat.mod_eq_of_lt (by omega : P.idxOf x+j-P.length < P.length)] at h'
  omega

theorem step_ne (hp : P.Nodup) (hx : x∈P) (hi : 0<i) (hj : i<P.length) :
    x ≠ step P x i := by simpa using step_distinct hp hx hi hj

theorem step_reaches (hx : x∈P) (hy : y∈P) : ∃ i<P.length, step P x i = y := by
  have h1 := List.idxOf_lt_length_iff.mpr hx
  have h2 := List.idxOf_lt_length_iff.mpr hy
  by_cases h : P.idxOf x ≤ P.idxOf y
  · refine ⟨P.idxOf y-P.idxOf x,by omega,?_⟩
    rw [step_get hx];simp [Nat.add_sub_of_le h,Nat.mod_eq_of_lt h2,List.getElem_idxOf]
  refine ⟨P.idxOf y+P.length-P.idxOf x,by omega,?_⟩
  rw [step_get hx]
  simp [Nat.add_sub_of_le (by omega : P.idxOf x ≤ P.idxOf y+P.length),
    Nat.add_mod_right,Nat.mod_eq_of_lt h2,List.getElem_idxOf]

theorem cycle_shift {U V : WalkList n} (hp : cycleOn G S (U++V)) : cycleOn G S (V++U) := by
  induction U generalizing V with
  | nil => simpa using hp
  | cons a U ih =>
    have h : cycleOn G S ((U++V)++[a]) := by
      rw [List.cons_append] at hp
      generalize he : U++V = R at hp ⊢
      cases R with
      | nil => have := hp.1;simp at this
      | cons b R => exact CycleBound.spin hp
    rw [List.append_assoc] at h
    simpa using ih (V:=V++[a]) h

def start (P : WalkList n) (x : Fin n) : WalkList n :=
  P.drop (P.idxOf x) ++ P.take (P.idxOf x)

theorem start_perm (P : WalkList n) (x : Fin n) : (start P x).Perm P :=
  List.perm_append_comm.trans (by rw [List.take_append_drop])

theorem start_cycle (hp : cycleOn G S P) (x : Fin n) : cycleOn G S (start P x) := by
  apply cycle_shift
  rwa [List.take_append_drop]

@[simp] theorem start_len (P : WalkList n) (x : Fin n) : (start P x).length = P.length :=
  (start_perm P x).length_eq

theorem start_get (hx : x∈P) (hi : i<P.length) :
    (start P x)[i]'(by simpa using hi) = step P x i := by
  have hlt := List.idxOf_lt_length_iff.mpr hx
  unfold start;rw [step_get hx]
  by_cases h : i < (P.drop (P.idxOf x)).length
  · rw [List.getElem_append_left h,List.getElem_drop]
    congr 1
    rw [Nat.mod_eq_of_lt (by rw [List.length_drop] at h;omega : P.idxOf x+i<P.length)]
  rw [List.getElem_append_right (Nat.le_of_not_lt h),List.getElem_take]
  congr 1
  rw [List.length_drop] at *
  rw [Nat.mod_eq_sub_mod (by omega : P.idxOf x+i≥P.length),
      Nat.mod_eq_of_lt (by omega : P.idxOf x+i-P.length < P.length)]
  omega

theorem start_get_opt (hx : x∈P) (hi : i<P.length) :
    (start P x)[i]? = some (step P x i) := by
  rw [List.getElem?_eq_getElem (by simpa using hi),start_get hx hi]

theorem start_head (hx : x∈P) : (start P x).head?=some x := by
  have h0 := List.idxOf_lt_length_iff.mpr hx
  rw [List.head?_eq_getElem?,start_get_opt hx (by omega),step_zero]

theorem start_end (hx : x∈P) :
    (start P x).getLast?=some (step P x (P.length-1)) := by
  have h0 := List.idxOf_lt_length_iff.mpr hx
  rw [List.getLast?_eq_getElem?,start_len,start_get_opt hx (by omega)]

/-- Cut an oriented cycle into two consecutive paths, keeping all four ends. -/
theorem two_arcs (hp : cycleOn G (allV n) P) (hx : x∈P) (hi : 0<i) (hlt : i<P.length) :
    ∃ U V, (U++V).Perm P ∧ pathOn G (allV n) U ∧ pathOn G (allV n) V ∧
      U.length=i ∧ U.head?=some x ∧ U.getLast?=some (step P x (i-1)) ∧
      V.head?=some (step P x i) ∧ V.getLast?=some (step P x (P.length-1)) := by
  let U := (start P x).take i
  let V := (start P x).drop i
  have he : U++V=start P x := List.take_append_drop i _
  have h : pathOn G (allV n) (U++V) := he.symm ▸ (openCycle (start_cycle hp x)).1
  have hu : U.length=i := by simp [U,Nat.min_eq_left (Nat.le_of_lt hlt)]
  have hv : 0<V.length := by simp [V];omega
  refine ⟨U,V,by rw [he];exact start_perm P x, vinePrefix h
    (by intro hh;rw [hh] at hu;simp at hu;omega),kpRight h
    (by intro hh;rw [hh] at hv;contradiction),hu,?_,?_,?_,?_⟩
  · unfold U
    rw [List.head?_eq_getElem?,List.getElem?_take]
    simp [hi,start_get_opt hx (show 0<P.length by omega)]
  · unfold U
    rw [List.getLast?_take,ite_eq_right (by omega),start_get_opt hx (by omega)]
    rfl
  · unfold V
    rw [List.head?_drop,start_get_opt hx hlt]
  have he' := start_end hx
  rw [←he,List.getLast?_append] at he'
  cases ht : V.getLast? with
  | none => simp at ht;rw [ht] at hv;contradiction
  | some a => rw [ht] at he';exact he'

theorem arcs_from (hp : cycleOn G (allV n) P) (hx : x∈P) (hi : 0<i) (hlt : i<P.length) :
    ∃ U V, (U++V).Perm P ∧ pathOn G (allV n) U ∧ pathOn G (allV n) V ∧
      U.length=i ∧ U.head?=some (step P x 1) ∧ U.getLast?=some (step P x i) ∧
      V.head?=some (step P (step P x i) 1) ∧ V.getLast?=some x := by
  obtain ⟨U,V,he,hu,hv,hl,hu',hu'',hv',hv''⟩ := two_arcs hp (step_mem hx 1) hi hlt
  refine ⟨U,V,he,hu,hv,hl,hu',?_,?_,?_⟩
  · rwa [step_add hp.2.1,show 1+(i-1)=i by omega] at hu''
  · rw [hv',step_add hp.2.1,step_add hp.2.1,Nat.add_comm 1]
  · rwa [step_inverse hp.2.1 _ (show 1≤P.length by omega)] at hv''

theorem opposite_arcs (hp : cycleOn G (allV n) P) (hx : x∈P) (hy : y∈P) (hne : x≠y) :
    ∃ U V, (U++V).Perm P ∧ pathOn G (allV n) U ∧ pathOn G (allV n) V ∧
      U.head?=some (step P x 1) ∧ U.getLast?=some y ∧
      V.head?=some (step P y 1) ∧ V.getLast?=some x := by
  obtain ⟨i,hi,rfl⟩ := step_reaches hx hy
  have hpos : 0<i := by apply Nat.pos_of_ne_zero;intro h;subst i;simp at hne
  obtain ⟨U,V,h,hu,hv,_,h'⟩ := arcs_from hp hx hpos hi
  exact ⟨U,V,h,hu,hv,h'⟩

theorem step_adj (hp : cycleOn G (allV n) P) (hx : x∈P) : adj G x (step P x 1) := by
  have h₁ := hp.1
  obtain ⟨e,he,hg⟩ := indexAdj (i:=0) (openCycle (start_cycle hp x)).1.2.2.2
    (start_cycle hp x).2.1 (by rw [← List.head?_eq_getElem?,start_head hx])
    (start_get_opt hx (by omega : 1<P.length))
  exact ⟨e,he,hg⟩

end
end OddForest
