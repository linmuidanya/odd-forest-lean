import OddForest.SpokeExclusion
import OddForest.CutRestore

/-! The union bound on omitted positions is strict when more than half the cycle is available. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {U A : VSet n} {x y z : Fin n} {a b r : Nat}


theorem consecutive (hp : P.Nodup) (hi : inside A (verts P))
    (hl : 1≤P.length) (hs : P.length<2*card A) : ∃ v, A v ∧ A (step P v 1) := by
  apply Classical.byContradiction
  intro hh
  have hd : apart A (side P A 1) := by
    rintro _ h ⟨v,hv,rfl⟩
    exact hh ⟨v,hv,h⟩
  have hi' : inside (unionV A (side P A 1)) (verts P) := by
    rintro _ (h|⟨v,hv,rfl⟩)
    · exact hi _ h
    exact step_mem (hi _ hv) 1
  have := cardMono hi'
  rw [card_union hd,step_side hp _ hl,cardList hp] at this
  omega

theorem repeated_omission (hp : longestCycle G (allV n) P) (hi : inside A (verts P))
    (hs : P.length<2*card A) (hu : inside U (outside (verts P))) (hc : 3≤card U) :
    ∃ x y z, U x ∧ U y ∧ x≠y ∧ A z ∧ ¬adj G x z ∧ ¬adj G y z := by
  obtain ⟨v,hv,hw⟩ := consecutive hp.1.2.1 hi (by have := hp.1.1;omega) hs
  let B : VSet n := fun x => U x ∧ ¬adj G x v
  have hb : inside B U := fun _ h => h.1
  by_cases hh : 2≤card B
  · obtain ⟨x,y,hx,hy,hxy⟩ := twoIn hh
    exact ⟨x,y,v,hx.1,hy.1,hxy,hv,hx.2,hy.2⟩
  have hd := card_diff hb
  obtain ⟨x,y,hx,hy,hxy⟩ := twoIn (by omega : 2≤card (diff U B))
  have he (z : Fin n) (hz : diff U B z) : ¬adj G z (step P v 1) :=
    nonconsecutive hp (hu _ hz.1) (hi _ hv) (Classical.byContradiction fun h => hz.2 ⟨hz.1,h⟩)
  exact ⟨x,y,_,hx.1,hy.1,hxy,hw,he _ hx,he _ hy⟩

theorem common_strict (hh : ∀ v, U v → card A≤valence G A v+r)
    (hx : U x) (hy : U y) (hne : x≠y) (hz : A z) (hxz : ¬adj G x z) (hyz : ¬adj G y z) :
    card A+1 ≤ card (fullNeighbors G U A)+card U*r := by
  let B := contacts G A x
  let C := contacts G A y
  let V := without (without U x) y
  let D := fullNeighbors G V A
  have hi : inside (unionV B C) (without A z) := by
    rintro v (h|h)
    · exact ⟨h.1,fun hh => hxz (hh ▸ h.2)⟩
    exact ⟨h.1,fun hh => hyz (hh ▸ h.2)⟩
  have h₁ := cardMono hi
  have h₂ := removeOneCard hz
  have h₃ := card_union_meet B C
  have h₄ : card A≤card B+r := hh x hx
  have h₅ : card A≤card C+r := hh y hy
  have h₆ : card A≤card D+card V*r := common_count (U:=V) (fun _ h => hh _ h.1.1)
  have h₇ := cardMono (show inside (unionV D (meet B C)) A from
    fun _ h => h.elim (fun h => h.1) (fun h => h.1.1))
  have h₈ := card_union_meet D (meet B C)
  have h₉ : inside (meet D (meet B C)) (fullNeighbors G U A) := by
    rintro v ⟨hd,hb,hc⟩
    refine ⟨hd.1,fun w hw => ?_⟩
    by_cases h : w=x
    · subst w;exact hb.2
    by_cases h' : w=y
    · subst w;exact hc.2
    exact hd.2 _ ⟨⟨hw,h⟩,h'⟩
  have := cardMono h₉
  have he : card U=card V+1+1 := by
    rw [←removeOneCard hx,←removeOneCard (show without U x y from ⟨hy,hne.symm⟩)]
  rw [he,Nat.succ_mul,Nat.succ_mul]
  omega

theorem ForbidsCut.cyclic (h : ForbidsCut G a b) (hp : longestCycle G (allV n) P)
    (ha : 2≤a) (hi : inside A (verts P)) (hs : P.length<2*card A)
    (hy : inside U (outside (verts P))) (hd : ∀ v, U v → deg G v≤b)
    (hv : ∀ v, U v → card A≤valence G A v+r) (hm : a+(a+1)*r≤card A+1) :
    card U≤a := by
  apply Nat.le_of_not_gt
  intro hu
  obtain ⟨Y,hy',hc⟩ := take_card (a:=a+1) hu
  obtain ⟨x,y,z,hx,hy₀,hne,hz,hxz,hyz⟩ := repeated_omission hp hi hs
    (U:=Y) (fun _ h => hy _ (hy' _ h)) (by omega)
  have hl := common_strict (U:=Y) (fun v hv' => hv v (hy' _ hv')) hx hy₀ hne hz hxz hyz
  rw [hc] at hl
  obtain ⟨D,hi',hs'⟩ := take_card (by omega : a≤card (fullNeighbors G Y A))
  exact h D Y hs' hc (fun _ hv' hw => hy _ (hy' _ hv') (hi _ (hi' _ hw).1))
    (fun _ h' => hd _ (hy' _ h')) (fun _ h' _ hw => (hi' _ hw).2 _ h')

end
end OddForest
