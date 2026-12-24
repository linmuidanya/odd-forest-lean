import OddForest.TripleCycle
import OddForest.Star

/-! A triple centred at a cycle vertex leaves its two neighbouring positions unavailable to any exterior spoke at circumference N−3. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a b x y : Fin n}


theorem open_oriented (hp : cycleOn G (allV n) P) (hab : adj (cycleGraph P) a b) :
    ∃ Q, pathOn G (allV n) Q ∧ P.Perm Q ∧ Q.head?=some a ∧ Q.getLast?=some b := by
  obtain ⟨e,he,hed⟩ := hab
  obtain ⟨Q,u,v,hq,hperm,hh,hl,hvu⟩ := openAtEdge hp hed
  have := pairVertices hvu
  have := pairVertices he
  have hor : (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by grind
  rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Q,hq,hperm,hh,hl⟩
  exact ⟨_,pathReverse hq,hperm.trans (List.reverse_perm _).symm,
    by simpa using hl,by simpa using hh⟩

theorem no_consecutive (hp : longestCycle G (allV n) P) (hx : x∉P)
    (hab : adj (cycleGraph P) a b) (ha : adj G a x) (hb : adj G b x) : False := by
  obtain ⟨e,he,hed⟩ := hab
  have h₀ : adj G x e.val.1 ∧ adj G x e.val.2 := by
    have := pairVertices he
    have := adjSym ha
    have := adjSym hb
    grind
  obtain ⟨Q,hq,hlen⟩ := insertCycle hp.1 hx hed h₀.1 h₀.2
  have := hp.2 Q hq
  have := hlen.length_eq
  simp at this
  omega

theorem paired_root_empty (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : longestCycle G (allV n) P) (hl : P.length+3=F.sum)
    (hab : adj (cycleGraph P) a b) (ha : 2 ≤ valence G (outside (verts P)) a) :
    valence G (outside (verts P)) b = 0 := by
  obtain ⟨x,y,hx,hy,hax,hay,hxy⟩ := twoAdj ha
  apply Nat.eq_zero_of_not_pos
  intro hb
  obtain ⟨z,hz,hbz⟩ := cardPos (S:=contacts G (outside (verts P)) b) hb
  have hxz : x ≠ z := by rintro rfl;exact no_consecutive hp hx hab hax hbz
  have hyz : y ≠ z := by rintro rfl;exact no_consecutive hp hy hab hay hbz
  obtain ⟨Q,hq,hperm,hh,hb'⟩ := open_oriented hp.1 hab
  have hl' := hperm.length_eq
  have hmin := hp.1.1
  cases Q with
  | nil => contradiction
  | cons r Q =>
    obtain rfl := Option.some.inj hh
    have hn : Q ≠ [] := by rintro rfl;simp at hl';omega
    have ht := kpRight (A:=[r]) (B:=Q) hq hn
    have hz' : z∉Q := fun h => hz (hperm.mem_iff.mpr (List.mem_cons_of_mem _ h))
    have hb'' : Q.getLast?=some b := by cases Q with
      | nil => contradiction
      | cons => simpa using hb'
    have hw := pathSnoc ht hb'' hbz trivial hz'
    apply hav
    apply repCopy hr
    apply two_pieces hk (threePath (adjSym hax) hay hxy) hw _ rfl
    · simp at hl' ⊢; omega
    intro v hv hv'
    have hv'' := List.mem_append.mp hv'
    have hno := (List.nodup_cons.mp hq.2.1).1
    have hx' : x∉Q := fun h => hx (hperm.mem_iff.mpr (List.mem_cons_of_mem _ h))
    have hy' : y∉Q := fun h => hy (hperm.mem_iff.mpr (List.mem_cons_of_mem _ h))
    have hrz : r ≠ z := fun h => hz (hperm.mem_iff.mpr (by simp [h]))
    simp [verts] at hv
    simp at hv''
    grind

theorem paired_cut (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : longestCycle G (allV n) P) (hl : P.length+3=F.sum)
    (h3 : ∀ x ∈ P, valence G (outside (verts P)) x ≤ 3) :
    2*size (bipart G (outside (verts P)) (verts P)) ≤ 3*P.length := by
  have hd : apart (verts P) (outside (verts P)) := fun _ h h' => h' h
  rw [bipartFlip,count_cut_list G hd hp.1.2.1]
  have h : ∀ e, cycleGraph P e →
      valence G (outside (verts P)) e.val.1+valence G (outside (verts P)) e.val.2≤3 := by
    intro e he
    have hv := CycleBound.endsCycle he
    have h₁ := h3 _ hv.1
    have h₂ := h3 _ hv.2
    have hab : adj (cycleGraph P) e.val.1 e.val.2 := ⟨e,by simp [edgeBetween,e.property],he⟩
    have := paired_root_empty hav hr hk hp hl hab
    have := paired_root_empty hav hr hk hp hl (adjSym hab)
    omega
  simpa [Nat.mul_comm] using CycleBound.pairCap (w:=valence G (outside (verts P))) (D:=3) hp.1 h

end
end OddForest
