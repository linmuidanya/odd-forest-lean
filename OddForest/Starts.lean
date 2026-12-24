import OddForest.Central

/-! Sliding the reduced component through the ordered hub blocks produces one potential start per component. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H X U V : VSet n} {L D R : WalkList n} {x y z : Fin n} {a b ρ : Nat} {slots blocks : List (WalkList n)} {q : Nat} {f : Fin n → Nat}


def Possible (D R : WalkList n) (a : Nat) (F : List Nat) (x : Fin n) :=
  ∃ L blocks, ((x::L)++List.flatten blocks).Perm R ∧ (x::L).length=a ∧
    pathSizes blocks=F ∧ neighboring D (x::L) ∧
    ∀ T∈blocks, neighboring D T ∧ 2≤T.length

theorem blockOrder (h : neighboring D blocks.flatten) (hx : L∈blocks) :
    neighboring D L := by
  obtain ⟨A,B,he⟩ := List.mem_iff_append.mp hx
  exact h.part (A:=A.flatten) (B:=B.flatten) (by simp [he,List.append_assoc])

theorem firstStart (h : neighboring D R) (ha : 1≤a)
    (hf : OddOrders F) (hs : ∀ k∈F,5≤k) (hl : 2*R.length+F.length=2*a+F.sum) :
    ∃ x, R.head?=some x ∧ Possible D R a F x := by
  have h₁ := hf.order
  have hi : a≤R.length := by omega
  have ht : 2*(R.drop a).length+F.length=F.sum := by rw [List.length_drop]; omega
  obtain ⟨blocks,hb,hF⟩ := divide_hubs hf ht
  have hh : neighboring D blocks.flatten :=
    h.part (A:=R.take a) (B:=[]) (by simp [hb])
  have hv := List.take_append_drop a R
  have hw : (R.take a).length=a := by simp [Nat.min_eq_left hi]
  cases he : R.take a with
  | nil => rw [he] at hw; simp at hw;omega
  | cons x L =>
    rw [he] at hw hv
    have hv' : R=(x::L)++blocks.flatten := by rw [hb,hv]
    refine ⟨x,by rw [←hv]; rfl,L,blocks,by rw [hv'],hw,hF,
      h.part (A:=[]) (B:=blocks.flatten) hv',?_⟩
    intro T hT
    refine ⟨blockOrder hh hT,?_⟩
    have hk : 2*T.length+1∈pathSizes blocks :=
      List.mem_map_of_mem (f:=fun U : WalkList n => 2*U.length+1) hT
    rw [hF] at hk
    have := hs _ hk
    omega

theorem possible_in (h : Possible D R a F x) : x∈R := by
  obtain ⟨L,blocks,hh,_⟩ := h
  exact hh.mem_iff.mp (List.mem_append.mpr (.inl List.mem_cons_self))

theorem prependBlock {A : WalkList n} {k : Nat} (hk : k=2*A.length+1)
    (hv : 2≤A.length) (hh : neighboring D A) (hp : Possible D R a F x) :
    Possible D (A++R) a (k::F) x := by
  obtain ⟨L,blocks,hu,hl,hf,hs,hb⟩ := hp
  refine ⟨L,A::blocks,?_,hl,?_,hs,?_⟩
  · rw [List.flatten_cons,←List.append_assoc]
    exact (List.perm_append_comm.append_right blocks.flatten).trans
      (by rw [List.append_assoc];exact hu.append_left _)
  · change (2*A.length+1)::pathSizes blocks=k::F
    rw [hk,hf]
  intro T hT
  rcases List.mem_cons.mp hT with rfl|hT
  · exact ⟨hh,hv⟩
  exact hb _ hT

theorem head_before {A B : WalkList n} (hh : 1≤A.length) (hx : (A++B).head?=some x) :
    x∈A := by
  cases A with
  | nil => simp at hh
  | cons y A =>
    have he : y=x := Option.some.inj hx
    exact List.mem_cons.mpr (Or.inl he.symm)

theorem allStarts (h : neighboring D R) (hd : R.Nodup) (ha : 1≤a)
    (hf : OddOrders F) (hs : ∀ k∈F,5≤k) (hl : 2*R.length+F.length=2*a+F.sum) :
    ∃ U : VSet n, card U=F.length+1 ∧ ∀ v,U v → Possible D R a F v := by
  induction F generalizing R with
  | nil =>
    obtain ⟨x,hx,hp⟩ := firstStart h ha hf hs hl
    exact ⟨verts [x],cardList (by simp),fun v hv => by
      obtain rfl := List.mem_singleton.mp hv
      exact hp⟩
  | cons k F ih =>
    have hf' : OddOrders F := fun _ hv => hf _ (List.mem_cons_of_mem _ hv)
    have hs' : ∀ i∈F,5≤i := fun _ hv => hs _ (List.mem_cons_of_mem _ hv)
    have hk := hf k List.mem_cons_self
    have hk' := hs k List.mem_cons_self
    have h₀ := hf'.order
    obtain ⟨x,hx,hp⟩ := firstStart h ha hf hs hl
    let A := R.take (k/2)
    let B := R.drop (k/2)
    have hr : R=A++B := (List.take_append_drop _ _).symm
    have h₁ : neighboring D A := h.part (A:=[]) (B:=B) hr
    have h₂ : neighboring D B := h.part (A:=A) (B:=[]) (by rwa [List.append_nil])
    rw [hr,List.nodup_append] at hd
    simp only [List.length_cons,List.sum_cons] at hl
    have hsA : A.length=k/2 := by unfold A; rw [List.length_take]; omega
    have ht := congrArg List.length hr
    rw [List.length_append] at ht
    obtain ⟨V,hV,hv⟩ := ih h₂ hd.2.1 hf' hs' (by omega)
    have hA : x∈A := head_before (B:=B) (by omega) (by rwa [←hr])
    have hn : ¬V x := fun hvx => hd.2.2 _ hA _ (possible_in (hv _ hvx)) rfl
    let U := fun v => V v ∨ v=x
    have hu := removeOneCard (X:=U) (x:=x) (.inr rfl)
    rw [show without U x=V by funext v;unfold U without;by_cases hh : v=x <;>simp [hh,hn]] at hu
    refine ⟨U,by rw [List.length_cons];omega,?_⟩
    rintro v (hm|rfl)
    · rw [hr]
      exact prependBlock (by omega) (by omega) h₁ (hv _ hm)
    exact hp

end
end OddForest
