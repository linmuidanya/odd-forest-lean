import OddForest.RootPair
import OddForest.Ends

/-! Exterior paths cannot replace a shorter arc of a longest cycle. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a b x y : Fin n} {i j z : Nat} {A B U : VSet n}


theorem contact_distance (hp : longestCycle G (allV n) P)
    (hq : pathOn G (outside (verts P)) Q) (h₁ : Q.head?=some x) (h₂ : Q.getLast?=some y)
    (ha : a∈P) (hax : adj G x a) (hi : 0<i) (hc : i<P.length) (hi' : i≤Q.length) :
    ¬adj G y (step P a i) := by
  intro hyb
  let b := step P a i
  have hb : b∈P := step_mem ha _
  obtain ⟨U,V,he,_,hv,hl,_,hu',hv',hv''⟩ := arcs_from hp.1 ha hi hc
  have hd := he.nodup_iff.mpr hp.1.2.1
  have hb' : b∈U := List.mem_of_getLast? hu'
  have hbn : b∉V := fun h => (List.nodup_append.mp hd).2.2 b hb' b h rfl
  have hh := pathPrepend hv hv' (step_adj hp.1 hb) trivial hbn
  have hh' : (b::V).getLast?=some a := by
    have hn := hv.1
    cases V with
    | nil => contradiction
    | cons => simpa using hv''
  have hA : apart (verts (b::V)) (verts Q) := by
    intro w hw hw'
    apply hq.2.2.1 _ hw'
    apply he.mem_iff.mp
    rcases List.mem_cons.mp hw with rfl|h
    · exact List.mem_append_left _ hb'
    exact List.mem_append_right _ h
  have h' : pathOn G (allV n) Q := ⟨hq.1,hq.2.1,fun _ _ => trivial,hq.2.2.2⟩
  have hq' := kpJoin hh h' hh' h₁ (adjSym hax) hA
  have h₃ : ((b::V)++Q).getLast?=some y := by
    rw [List.getLast?_append,h₂];rfl
  have hlen := he.length_eq
  rw [List.length_append] at hlen
  have hm := hp.1.1
  have hc' := kpClose hq' (u:=b) rfl h₃ hyb (by simp;omega)
  have := hp.2 _ hc'
  simp only [List.length_append,List.length_cons] at this
  omega

def separated (P : WalkList n) (A B : VSet n) (z : Nat) : Prop :=
  ∀ a, A a → ∀ i, 0 < i → i ≤ z → ¬B (step P a i)

theorem self_spaced (hp : longestCycle G (allV n) P) (hx : x∉P) :
    separated P (contacts G (verts P) x) (contacts G (verts P) x) 1 := by
  intro a ha i hi hi' h
  obtain rfl : i=1 := by omega
  exact nonconsecutive hp hx ha.1 ha.2 h.2

theorem other_spaced (hp : longestCycle G (allV n) P)
    (hq : pathOn G (outside (verts P)) Q) (h₁ : Q.head?=some x) (h₂ : Q.getLast?=some y)
    (hz : z ≤ Q.length) (hc : z<P.length) :
    separated P (contacts G (verts P) x) (contacts G (verts P) y) z := by
  intro a ha i hi hi' h
  exact contact_distance hp hq h₁ h₂ ha.1 ha.2 hi (by omega) (by omega) h.2

structure Spacing (P : WalkList n) (A B : VSet n) (z : Nat) : Prop where
  distinct : P.Nodup
  range : z < P.length
  pos : 1 ≤ z
  left : inside A (verts P)
  right : inside B (verts P)
  quiet : separated P (unionV A B) (unionV A B) 1
  forward : separated P A B z
  backward : separated P B A z

theorem spacing_path (hp : longestCycle G (allV n) P)
    (hq : pathOn G (outside (verts P)) Q) (h₁ : Q.head?=some x) (h₂ : Q.getLast?=some y)
    (hz : z ≤ Q.length) (hc : z<P.length) (hz' : 1 ≤ z) :
    Spacing P (contacts G (verts P) x) (contacts G (verts P) y) z := by
  have ha := other_spaced hp hq h₁ h₂ hz hc
  have hb := other_spaced hp (pathReverse hq) (x:=y) (y:=x)
    (by simpa using h₂) (by simpa using h₁) (by simpa) hc
  have hx := self_spaced hp (x:=x) (hq.2.2.1 _ (List.mem_of_head? h₁))
  have hy := self_spaced hp (x:=y) (hq.2.2.1 _ (List.mem_of_getLast? h₂))
  refine ⟨hp.1.2.1,hc,hz',fun _ h => h.1,fun _ h => h.1,?_,ha,hb⟩
  intro a ha' i hi hi' h
  rcases ha' with h1|h1 <;> rcases h with h2|h2
  · exact hx a h1 i hi hi' h2
  · exact ha a h1 i hi (by omega) h2
  · exact hb a h1 i hi (by omega) h2
  · exact hy a h1 i hi hi' h2

end
end OddForest
