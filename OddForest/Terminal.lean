import OddForest.FourBase

/-! A longest path endpoint in an induced subgraph. Only its neighbours in that subgraph may be charged against the circumference. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n} {d l : Nat}


theorem longest_reverse (hp : longest G S P) : longest G S P.reverse :=
  ⟨pathReverse hp.1,fun _ hq => by rw [List.length_reverse];exact hp.2 _ hq⟩

theorem longest_terminal (hp : longest G S P) (hh : P.head?=some x)
    (hd : 1≤d) (hs : ∀ Q, cycleOn G S Q → Q.length ≤ d+1) :
    valence G S x ≤ d ∧ valence G S x < P.length := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
  have hi : inside (contacts G S x) (verts (t.take d)) := by
    intro y hy
    obtain ⟨hv,ha⟩ := hy
    have hmem : y ∈ x::t := by
      apply Classical.byContradiction;intro hn
      have := hp.2 _ (pathPrepend hp.1 rfl (adjSym ha) hv hn)
      simp only [List.length_cons] at this
      omega
    have ht := (List.mem_cons.mp hmem).resolve_left (adjNe ha).symm
    have hm : y ∈ t.take d ++ t.drop d := by simpa using ht
    rcases List.mem_append.mp hm with h|h
    · exact h
    obtain ⟨U,V,he⟩ := List.mem_iff_append.mp h
    have hlen : d≤t.length := by
      have hh := congrArg List.length he
      simp only [List.length_drop,List.length_append,List.length_cons] at hh
      omega
    let Q := (x::(t.take d++U))++[y]
    have heq : x::t=Q++V := by
      have ht : t=t.take d++(U++y::V) := by rw [←he,List.take_append_drop]
      unfold Q
      simp only [List.cons_append,List.append_assoc]
      exact congrArg (List.cons x) ht
    have hQ := vinePrefix (P:=Q) (Q:=V) (heq ▸ hp.1 : pathOn G S (Q++V)) (by simp [Q])
    have hl : Q.length=d+U.length+2 := by simp [Q,Nat.min_eq_left hlen];omega
    have hcy := kpClose hQ (u:=x) (v:=y) rfl (by unfold Q;rw [List.getLast?_append];rfl)
      (adjSym ha) (by omega)
    have := hs Q hcy
    omega
  have h := cardMono hi
  rw [cardList ((List.nodup_cons.mp hp.1.2.1).2.sublist (List.take_sublist _ _)),List.length_take] at h
  rw [List.length_cons]
  change card (contacts G S x) ≤ d ∧ card (contacts G S x) < _
  omega

theorem apart_circumference (hav : avoids c F) (ho : Optimal c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+l+2=F.sum)
    (hs : inside S (outside (verts P))) (Q : WalkList n) (hq : cycleOn G S Q) :
    Q.length ≤ l+1 := by
  have := disjoint_cycles hav ho (by omega) hp
    (show cycleOn G (allV n) Q from ⟨hq.1,hq.2.1,fun _ _ => trivial,hq.2.2.2⟩)
    (fun z hz => hs z (hq.2.2.1 _ hz))
  omega

theorem active_join (hav : avoids c F) (hr : rep c G)
    (hp : cycleOn G (allV n) P) (hl : P.length+l+2=F.sum)
    (hs : inside S (outside (verts P)))
    (hq : pathOn G S Q) (hh : Q.head?=some x) (hx : 0<valence G (verts P) x) :
    Q.length ≤ l+1 := by
  obtain ⟨v,hv,ha⟩ := cardPos (S:=contacts G (verts P) x) hx
  have := join_length hav hr (by omega) hp hv hq hh (fun z hz => hs _ (hq.2.2.1 _ hz)) (adjSym ha)
  omega

end
end OddForest
