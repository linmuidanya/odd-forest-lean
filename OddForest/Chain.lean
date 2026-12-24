import OddForest.Chord

/-! Common neighbors surviving one color exclusion and alternating chains of any odd order. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {A B U : VSet n} {a b : Nat} {R : List Nat} {x y z : Fin n} {e : Edge n}


def joint (G : Graph n) (A : VSet n) (x y : Fin n) :=
  meet (contacts G A x) (contacts G A y)

theorem joint_lower (G : Graph n) (A : VSet n) (x y : Fin n) :
    valence G A x + valence G A y ≤ card A + card (joint G A x y) := by
  have h := card_union_meet (contacts G A x) (contacts G A y)
  have h₀ := cardMono (show inside (unionV (contacts G A x) (contacts G A y)) A from
    fun _ h => h.elim (fun u => u.1) (fun u => u.1))
  unfold joint valence contacts at *
  omega

def excluded (c : Coloring n) (G : Graph n) (A : VSet n) (i : Nat) : VSet n :=
  fun x => A x ∧ ∃ y, ¬A y ∧ ∃ e∈edgeBetween y x, G e ∧ c e=i

theorem excluded_le (hr : rainbow c G) (A : VSet n) (i : Nat) :
    card (excluded c G A i)≤1 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨u,v,⟨hu,y,hy,e,he,hg,hc⟩,⟨hv,z,hz,f,hf,hg',hc'⟩,hne⟩ := twoIn h
  obtain rfl := repInject hr hg hg' (hc.trans hc'.symm)
  have := pairVertices he
  have := pairVertices hf
  grind

theorem unexcluded {i : Nat} (ha : A x) (hb : ¬A y) (hh : ¬excluded c G A i x)
    (he : adj G y x) : adj (EvenForest.discard c G [i]) y x := by
  obtain ⟨f,hf,hg⟩ := he
  exact ⟨f,hf,hg,fun h => hh ⟨ha,y,hb,f,hf,hg,by simpa using h⟩⟩

theorem joint_after (hr : rainbow c G) (hx : ¬A x) (hy : ¬A y) (i : Nat) :
    card (joint G A x y) ≤ card (joint (EvenForest.discard c G [i]) A x y)+1 := by
  have h₁ : inside (diff (joint G A x y) (excluded c G A i))
      (joint (EvenForest.discard c G [i]) A x y) := by
    rintro u ⟨⟨⟨hu,hx'⟩,⟨_,hy'⟩⟩,hn⟩
    exact ⟨⟨hu,unexcluded hu hx hn hx'⟩,hu,unexcluded hu hy hn hy'⟩
  have h₂ := cardMono (show inside (meet (joint G A x y) (excluded c G A i))
      (excluded c G A i) from fun _ h => h.2)
  have := card_meet (joint G A x y) (excluded c G A i)
  have := cardMono h₁
  have := excluded_le hr A i
  omega

theorem gap_path (hn : (x::P).Nodup) (hd : apart (verts (x::P)) A)
    (hg : ∀ u∈x::P, ∀ v∈x::P, u≠v → P.length≤card (joint G A u v)) :
    ∃ Q, pathOn G (allV n) Q ∧ Q.head?=some x ∧ Q.getLast?=(x::P).getLast? ∧
      Q.length=2*P.length+1 ∧ inside (verts (x::P)) (verts Q) ∧
      ∀ z∈Q, z∈x::P ∨ A z := by
  induction P generalizing x with
  | nil =>
    exact ⟨[x],pathSingleton _ trivial,rfl,rfl,rfl,fun _ h => h,fun _ h => Or.inl h⟩
  | cons y P ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨Q,hQ,h₁,h₂,h₃,hi,hj⟩ := ih hn (fun z hz => hd z (List.mem_cons_of_mem _ hz))
      (fun u hu v hv he => Nat.le_trans (Nat.le_succ _) (hg _ (List.mem_cons_of_mem _ hu)
        _ (List.mem_cons_of_mem _ hv) he))
    have hcard := card_diff hi
    rw [cardList hQ.2.1,cardList hn,List.length_cons,h₃] at hcard
    have hp := hg _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
      (fun h => hx (h ▸ List.mem_cons_self))
    rw [List.length_cons] at hp
    have ht : ∃ z, joint G A x y z ∧ z∉Q := by
      apply Classical.byContradiction
      intro h
      have hs : inside (joint G A x y) (diff (verts Q) (verts (y::P))) :=
        fun z hz => ⟨Classical.byContradiction (fun h' => h ⟨z,hz,h'⟩),
          fun hv => hd _ (List.mem_cons_of_mem _ hv) hz.1.1⟩
      have := cardMono hs
      omega
    obtain ⟨z,⟨⟨hz,hxz⟩,⟨_,hyz⟩⟩,hz'⟩ := ht
    have h₀ : x∉z::Q := by
      intro h
      rcases List.mem_cons.mp h with h|h
      · exact hd x List.mem_cons_self (h.symm ▸ hz)
      exact (hj x h).elim hx (hd x List.mem_cons_self)
    have ht := pathPrepend hQ h₁ (adjSym hyz) trivial hz'
    refine ⟨x::z::Q,pathPrepend ht rfl hxz trivial h₀,rfl,?_,?_,?_,?_⟩
    · obtain ⟨V,rfl⟩ := List.head?_eq_some_iff.mp h₁
      rw [List.getLast?_cons_cons,List.getLast?_cons_cons,h₂,List.getLast?_cons_cons]
    · simp only [List.length_cons];omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hi _ hv))
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact Or.inl List.mem_cons_self
    rcases List.mem_cons.mp hv with rfl|hv
    · exact Or.inr hz
    exact (hj _ hv).imp_left (List.mem_cons_of_mem _)


theorem HardCase.no_chain (h : HardCase F n) (hav : avoids c F) (hr : rep c G)
    (hc : size G=forcing F n) (hperm : ((2*a+1)::R).Perm F) (ha : 2≤a)
    (hp : pathOn (EvenForest.discard c G [c e]) (allV n) P) (hlen : P.length=2*a+1)
    (h₁ : P.head?=some x) (h₂ : P.getLast?=some y) (he : e∈edgeBetween y x)
    (hU : card U=a+1) (hi : inside U (verts P)) (hv : ∀ v, U v → deg G v≤hubs F) :
    False := by
  let A := diff (verts P) U
  have hA : card A=a := by
    have hs := card_diff hi
    rw [cardList hp.2.1] at hs
    unfold A
    omega
  let S := diff (outside U) A
  have hd : apart U A := fun _ hu h' => h'.2 hu
  have hS : apart (verts P) S := fun _ hx hx' => hx'.2 ⟨hx,hx'.1⟩
  have ht : card S=n-(2*a+1) := by
    have := card_diff (show inside A (outside U) from fun _ h hu => hd _ hu h)
    have := cardOutside U
    unfold S
    omega
  have hsum := hperm.sum_nat
  have ht' := hperm.length_eq
  rw [List.sum_cons] at hsum
  rw [List.length_cons] at ht'
  have hq := h.many
  have hn := h.host
  have hb : a≤hubs F := by
    have ho : OddOrders R := fun _ hu => h.odd.2 _ (hperm.mem_iff.mp (List.mem_cons_of_mem _ hu))
    have := ho.order
    have := h.odd.order
    omega
  have hs := arbitrary_drop hA hU hd hb hv
  have h₀ := drop_budget (n:=n) h.odd h.long (by omega) hperm (m:=n-(2*a+1))
    (by omega) (by omega)
  have hau : antiRamsey (card S) R<countIn G S := by
    rw [ht,h.prev a R ha hperm]
    unfold S
    unfold forcing at h₀ hc
    omega
  exact chord_restore hp h₁ h₂ he hlen (by omega) hperm hav hr.1 hS hau

theorem HardCase.joint_cap (h : HardCase F n) (hav : avoids c F) (hr : rep c G)
    (hc : size G=forcing F n) (hperm : ((2*a+1)::R).Perm F) (ha : 2≤a)
    (hd : apart U A) (hv : ∀ v,U v → deg G v≤hubs F)
    (hj : ∀ u,U u → ∀ v,U v → u≠v → a+1≤card (joint G A u v)) :
    card U≤a := by
  apply Nat.le_of_not_gt
  intro hu
  obtain ⟨V,hv',hV⟩ := take_card (a:=a+1) hu
  have hlen : (vertices V).length=a+1 := hV
  obtain ⟨x,P,he⟩ := List.exists_cons_of_ne_nil
    (show vertices V≠[] by intro h;rw [h] at hlen;simp at hlen)
  have hi : ∀ v∈x::P,U v := by rw [←he]; exact fun _ hv => hv' _ (vertexMem.mp hv)
  have hh := distinctVertices V
  rw [he] at hh
  rw [he,List.length_cons] at hlen
  have hp : P≠[] := by intro h;rw [h] at hlen;simp at hlen;omega
  obtain ⟨y,hy⟩ : ∃ y,P.getLast?=some y := by
    cases h : P.getLast? with
    | none => exact False.elim (hp (List.getLast?_eq_none_iff.mp h))
    | some z => exact ⟨z,rfl⟩
  have hy' := hy
  obtain ⟨L,hL⟩ := List.getLast?_eq_some_iff.mp hy'
  have hne : y≠x := by
    intro h
    exact (List.nodup_cons.mp hh).1 (by rw [hL,h];simp)
  obtain ⟨e,hₑ⟩ := pairExists hne
  obtain ⟨Q,hQ,h₁,h₂,h₃,ht,_⟩ := gap_path (G:=EvenForest.discard c G [c e]) hh
    (fun z hz => hd z (hi _ hz)) (by
      intro u hu v hv he
      have h₀ := hj _ (hi _ hu) _ (hi _ hv) he
      have := joint_after hr.1 (hd _ (hi _ hu)) (hd _ (hi _ hv)) (c e)
      omega)
  have hend : (x::P).getLast?=some y := by
    cases P with
    | nil => contradiction
    | cons z t => exact hy
  exact h.no_chain hav hr hc hperm ha hQ (by omega) h₁ (h₂.trans hend)
    (by rw [hₑ];simp) hV (fun z hz => ht _ (by rw [←he]; exact vertexMem.mpr hz))
      (fun z hz => hv z (hv' _ hz))

theorem HardCase.supply_limit (h : HardCase F n) (hav : avoids c F) (hr : rep c G)
    (hc : size G=forcing F n) (hperm : ((2*a+1)::R).Perm F) (ha : 2≤a)
    (hd : apart U A) (hv : ∀ v,U v → deg G v≤hubs F)
    (hj : ∀ u,U u → card A+a<2*valence G A u) :
    card U≤a := by
  apply h.joint_cap hav hr hc hperm ha hd hv
  intro u hu v hv _
  have := hj _ hu
  have := hj _ hv
  have := joint_lower G A u v
  omega

end
end OddForest
