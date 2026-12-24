import OddForest.Representatives
import OddForest.ShortBound

/-! Block attachments in possibly disconnected representatives. The
edge-charge induction adapts the corresponding public proof of D.-L. Wang.
The underlying circumference inequality is Erdős–Gallai. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n}
  {P Q : WalkList n} {S B : VSet n} {x y : Fin n}

/-- Wang, EvenForest.Blocks.countTouchingComponents, with the left side doubled
for a half-integral price per vertex. -/
theorem twiceTouchingComponents {k : Nat} (G : Graph n) (B : VSet n)
    (hcomp : ∀ S, component G (outside B) S → 2*size (fun e => G e ∧ meets S e) ≤ k * card S) :
    2*size G ≤ 2*countIn G B + k * (n-card B) := by
  let J := fun (T : VSet n) (e : Edge n) => G e ∧ meets T e
  let rec aux (d : Nat) (T : VSet n) (hd : card T ≤ d) (hi : inside T (outside B))
      (hc : ∀ x y, T x → outside B y → adj G x y → T y) :
      2*size (J T) ≤ k*card T := by
    by_cases hpos : 0 < card T
    · obtain ⟨x,hx⟩ := cardPos hpos
      obtain ⟨U,hu,hux⟩ := componentAt G (hi x hx)
      have hsub : inside U T :=
        propagate hu.2.1 hux hx (fun i j hit _ hj => hc i j hit (hu.1 j hj))
      let V := diffV T U
      have hv : inside V T := fun _ h => h.1
      have hv' : inside V (outside B) := fun _ h => hi _ h.1
      have hlt : card V < card T := cardStrict hv hx (fun h => h.2 hux)
      have hcl : ∀ i j, V i → outside B j → adj G i j → V j := by
        intro i j hiv hj ha
        exact ⟨hc i j hiv.1 hj ha,fun hj' => hiv.2 (hu.2.2 _ _ hj' (hv' _ hiv) (adjSym ha))⟩
      have hsum := disjointCard (show apart U V from fun _ hu hv => hv.2 hu) hsub hv
      have hle : size (J T) ≤ size (J U) + size (J V) := by
        have h := lenSubset (edgeListNodup (J T)) (r := edges (J U) ++ edges (J V)) (by
          intro e he
          simp only [memEdges,List.mem_append,J,meets,V,diffV] at he ⊢
          grind)
        rw [List.length_append] at h
        exact h
      have h1 : 2*size (J U) ≤ k*card U := hcomp U hu
      have h2 := aux (d-1) V (by omega) hv' hcl
      have h3 := Nat.mul_le_mul_left k hsum
      rw [Nat.mul_add] at h3
      omega
    have hn : ∀ x, ¬ T x := by
      intro x hx
      have hh : 1 ≤ card T := lenSubset (show [x].Nodup by simp)
        (r := vertices T) (by intro y h;rw [List.mem_singleton] at h;subst y;exact vertexMem.mpr hx)
      omega
    have he : edges (J T) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e h
      exact ((memEdges _).mp h).2.elim (hn _) (hn _)
    simp [size,he]
  termination_by d
  have h := aux (card (outside B)) (outside B) (Nat.le_refl _) (fun _ h => h)
    (fun _ _ _ h _ => h)
  have hs : size G = countIn G B + size (J (outside B)) := by
    apply splitSize G (induced G B) (J (outside B))
    · intro e
      unfold induced endsIn J meets outside
      grind
    intro e
    unfold induced endsIn J meets outside
    grind
  rw [show n-card B = card (outside B) by have := cardOutside B;omega]
  omega


theorem oneAttachment (hb : block G (allV n) B) (hs : component G (outside B) S) :
    ∃ v, B v ∧ ∀ x y, B x → S y → adj G x y → x = v := by
  by_cases hex : ∃ v, B v ∧ ∃ y, S y ∧ adj G v y
  · obtain ⟨v,hv,y,hy,ha⟩ := hex
    refine ⟨v,hv,?_⟩
    intro w z hw hz ha'
    apply Classical.byContradiction
    intro hn
    obtain ⟨Q,hq,hh,hl⟩ := hs.2.1.2 _ _ hy hz
    have ht := blockEar hb.2.1 hv hw (Ne.symm hn) ha ha'
      (pathWiden hq (T := allV n) (fun _ _ => trivial)) hh hl
      (fun i h => hs.1 _ (hq.2.2.1 i h))
    exact hs.1 y hy (hb.2.2 _ (fun _ h => Or.inl h) (fun _ _ => trivial) ht y
      (Or.inr (List.mem_of_head? hh)))
  obtain ⟨v,hv⟩ := hb.2.1.2.1.1
  exact ⟨v,hv,fun x y hx hy ha => False.elim (hex ⟨x,hx,y,hy,ha⟩)⟩

theorem adjoin_card (S : VSet n) (x : Fin n) (hx : ¬ S x) :
    card (fun y => S y ∨ y=x) = card S+1 := by
  change (vertices (fun y => S y ∨ y=x)).length = (x :: vertices S).length
  apply lenAgree (distinctVertices _) (List.nodup_cons.mpr
    ⟨fun h => hx (vertexMem.mp h),distinctVertices _⟩)
  intro z
  simp only [vertexMem,List.mem_cons,or_comm]

theorem joined_at_one (hav : avoids c F) (hr : rep c G) (hpos : 0 < F.sum)
    (hp : cycleOn G (allV n) P) (hx : x ∈ P) (hq : pathOn G S Q)
    (hh : Q.head? = some x) (hl : 2 ≤ Q.length)
    (hi : ∀ z ∈ Q, z ∈ P → z = x) :
    P.length + Q.length ≤ F.sum := by
  obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp hh
  cases R with
  | nil => simp at hl
  | cons y R =>
    have hd := List.nodup_cons.mp hq.2.1
    have ht : pathOn G S (y::R) := ⟨by simp,hd.2,
      fun _ h => hq.2.2.1 _ (List.mem_cons_of_mem _ h),
      (linkSplit (G:=G) (P:=[x]) (Q:=y::R) hq.2.2.2).2⟩
    have hno : ∀ z ∈ y::R, z ∉ P := fun z hz h =>
      hd.1 ((hi z (List.mem_cons_of_mem x hz) h) ▸ hz)
    have ha := indexAdj (P:=x::y::R) (G:=G) (i:=0) (x:=x) (y:=y)
      hq.2.2.2 hq.2.1 rfl rfl
    have hh := join_length hav hr hpos hp hx ht rfl hno ha
    simp only [List.length_cons] at hh ⊢
    omega

theorem chargeComponent (hav : avoids c F) (ho : Optimal c G)
    (hpos : 0 < F.sum) (hb : cycleBlock G P B)
    (hs : component G (outside B) S) :
    2*size (fun e => G e ∧ meets S e) ≤ (F.sum-P.length)*card S := by
  obtain ⟨v,hv,hattach⟩ := oneAttachment hb.2.1 hs
  have hv' : ¬ S v := fun h => hs.1 _ h hv
  let U : VSet n := fun z => S z ∨ z=v
  have hU : card U = card S+1 := adjoin_card S v hv'
  have hcy : ∀ Q, cycleOn G U Q → Q.length ≤ F.sum-P.length := by
    intro Q hq
    have hq' : cycleOn G (allV n) Q := ⟨hq.1,hq.2.1,fun _ _ => trivial,hq.2.2.2⟩
    by_cases h : v ∈ Q
    · obtain ⟨R,hR,hh,hl⟩ := rootCyclePath hb hv
      have hr : ∀ z ∈ R, z ∈ Q → z=v := fun z hz hm =>
        (hq.2.2.1 _ hm).resolve_left (fun hs' => hs.1 _ hs' (hR.2.2.1 _ hz))
      have hp := hb.1.1.1
      have hh' := joined_at_one hav ho.repr hpos hq' h hR hh (by omega) hr
      omega
    have hd : ∀ z ∈ Q, z ∉ P := by
      intro z hz hz'
      rcases hq.2.2.1 _ hz with hu|rfl
      · exact hs.1 _ hu (hb.2.2 _ hz')
      exact h hz
    have := disjoint_cycles hav ho hpos hb.1.1 hq' hd
    omega
  have hk : 2 ≤ F.sum-P.length := by
    have hp := hb.1.1.1
    have hb' : P.length + 1 ≤ n := by
      have hm := cardMono hb.2.2
      rw [cardList hb.1.1.2.1] at hm
      obtain ⟨w,hw⟩ := hs.2.1.1
      have hvv := cardStrict (show inside B (allV n) from fun _ _ => trivial)
        (x:=w) trivial (hs.1 _ hw)
      rw [cardAll] at hvv
      omega
    by_cases h : F.sum ≤ n
    · have := cycle_room hav ho hpos h hb.1.1
      omega
    omega
  have hcount := egCycleBound hk (by omega : 0 < card U) hcy
  have hsub : size (fun e => G e ∧ meets S e) ≤ countIn G U := by
    have aux (x y : Fin n) (hx : S x) (ha : adj G x y) : U y := by
      by_cases hy : B y
      · exact Or.inr (hattach _ _ hy hx (adjSym ha))
      exact Or.inl (hs.2.2 _ _ hx hy ha)
    apply sizeMono
    rintro e ⟨hg,he⟩
    refine ⟨hg,?_⟩
    rcases he with h|h
    · exact ⟨Or.inl h,aux _ _ h (edgeAdj hg)⟩
    exact ⟨aux _ _ h (adjSym (edgeAdj hg)),Or.inl h⟩
  rw [hU,Nat.mul_succ] at hcount
  omega

theorem block_budget (hav : avoids c F) (ho : Optimal c G)
    (hpos : 0 < F.sum) (hb : cycleBlock G P B) :
    2*size G ≤ 2*countIn G B + (F.sum-P.length)*(n-card B) :=
  twiceTouchingComponents G B (fun _ hs => chargeComponent hav ho hpos hb hs)

end
end OddForest
