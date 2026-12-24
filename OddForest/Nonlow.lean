import OddForest.Terminal

/-! Nonlow vertices and the disjoint-cycle budget. At the endpoint z = ℓ+1 the opposite contact excludes even a single additional exterior neighbour. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n} {l q b z r : Nat} {A B : VSet n}


def highRows (F : List Nat) (G : Graph n) (P : WalkList n) :=
  diff (outside (verts P)) (low F G)

theorem low_remainder (h : LocalTriples F G) (x : Fin n) (P : WalkList n) :
    valence G (outside (verts P)) x ≤ valence G (highRows F G P) x + 2 := by
  have hi : inside (highRows F G P) (outside (verts P)) := fun _ h => h.1
  have hd : inside (diff (outside (verts P)) (highRows F G P)) (low F G) :=
    fun _ h => Classical.byContradiction (fun hn => h.2 ⟨h.1,hn⟩)
  rw [valence_add _ hi]
  exact Nat.add_le_add_left (h.bound hd) _

theorem high_head (hf : IsOddLinearForest F) (hav : avoids c F) (ho : Optimal c G)
    (hc : LocalTriples F G) (hp : longestCycle G (allV n) P)
    (hl : P.length+l+2=F.sum) (hr : 2*hubs F+2≤P.length) (hd : 3≤l)
    (hq : longest G (highRows F G P) Q) (hh : Q.head?=some x) :
    0<valence G (verts P) x ∧ valence G (highRows F G P) x < Q.length := by
  have he := hf.order
  have hu := hf.minHubs
  have h₀ := (allowance_lower (by omega : 3≤F.length)).2.2 (by omega)
  have hi : inside (highRows F G P) (outside (verts P)) := fun _ h => h.1
  have := longest_terminal hq hh (by omega : 1≤l) (apart_circumference hav ho hp.1 hl hi)
  have high := (hq.1.2.2.1 x (List.mem_of_head? hh)).2
  unfold low at high
  have := low_remainder hc x P
  have := valence_partition G (verts P) x
  omega

theorem high_contact (hf : IsOddLinearForest F) (hav : avoids c F) (ho : Optimal c G)
    (hc : LocalTriples F G) (hp : longestCycle G (allV n) P)
    (hl : P.length+l+2=F.sum) (hr : 2*hubs F+2≤P.length) (hd : 3≤l)
    (hq : longest G (highRows F G P) Q) (hh : Q.head?=some x) (ht : Q.getLast?=some y) :
    hubs F+2-Q.length+(if Q.length=l+1 then 1 else 0) ≤ valence G (verts P) x := by
  have he := hf.order
  have hu := hf.minHubs
  have h₀ := (allowance_lower (by omega : 3≤F.length)).2.2 (by omega)
  have hi : inside (highRows F G P) (outside (verts P)) := fun _ h => h.1
  have h1 := high_head hf hav ho hc hp hl hr hd hq hh
  have high := (hq.1.2.2.1 x (List.mem_of_head? hh)).2
  unfold low at high
  have := low_remainder hc x P
  have := valence_partition G (verts P) x
  split
  · rename_i heq
    have h2 := (high_head hf hav ho hc hp hl hr hd (longest_reverse hq)
      (x:=y) (by simpa using ht)).1
    have hY : pathOn G (outside (verts P)) Q.reverse := by
      have hh' := (longest_reverse hq).1
      exact ⟨hh'.1,hh'.2.1,fun _ h => hi _ (hh'.2.2.1 _ h),hh'.2.2.2⟩
    have hsub : inside (contacts G (outside (verts P)) x)
        (contacts G (highRows F G P) x) := by
      intro v hv
      refine ⟨?_,hv.2⟩
      apply Classical.byContradiction;intro hv'
      have hz := pathSnoc hY (x:=x) (by simpa using hh) hv.2 hv.1
        (fun hz => hv' ((longest_reverse hq).1.2.2.1 _ hz))
      have hj := active_join hav ho.repr hp.1 hl (fun _ h => h) hz
        (by simp [List.head?_append,ht] : (Q.reverse++[v]).head?=some y) h2
      simp at hj
      omega
    have hm : valence G (outside (verts P)) x ≤ valence G (highRows F G P) x := cardMono hsub
    omega
  omega

theorem contact_contradiction (h : Spacing P A B z) (hq : q≤b+1)
    (hz : 2≤z) (hd : 3≤l) (hl : l+2≤q) (hc : P.length+l=2*b+q) (hu : z≤l+1)
    (he : r=b+2-z+(if z=l+1 then 1 else 0)) (ha : r≤card A) (hb : r≤card B) : False := by
  by_cases hz' : z=2
  · subst z
    have := h.edge
    omega
  have hr : b+2≤r+z := by omega
  rcases h.long (by omega) ha hb with h'|h'
  · have hd' : (z-1)*(b-z)≥b-z := Nat.le_mul_of_pos_left _ (by omega)
    have he' : (b+2-z)*(z+1)=(z-1)*(b-z)+2*b+2 := by
      have := Nat.sub_add_cancel (by omega : z≤b)
      have := Nat.sub_add_cancel (by omega : z≤b+2)
      have := Nat.sub_add_cancel (by omega : 1≤z)
      grind
    split at he
    · rw [he,Nat.add_mul,Nat.one_mul] at h';omega
    rw [he,Nat.add_zero] at h';omega
  omega

theorem high_independent (hf : IsOddLinearForest F) (hav : avoids c F) (ho : Optimal c G)
    (hc : LocalTriples F G) (hp : longestCycle G (allV n) P)
    (hl : P.length+l+2=F.sum) (hr : 2*hubs F+2≤P.length) (hd : 3≤l) :
    quiet G (highRows F G P) := by
  intro u hu v hv ha
  obtain ⟨Q,hq⟩ := getLongest G hu
  have hlen : 2≤Q.length := hq.2 _ (edge_on ha hu hv)
  have hne := hq.1.1
  let x := Q.head hne
  let y := Q.getLast hne
  have hx : Q.head?=some x := List.head?_eq_some_head hne
  have hy : Q.getLast?=some y := List.getLast?_eq_some_getLast hne
  have he := hf.order
  have hm := hf.minHubs
  have hi : inside (highRows F G P) (outside (verts P)) := fun _ h => h.1
  have hY : pathOn G (outside (verts P)) Q :=
    ⟨hq.1.1,hq.1.2.1,fun _ h => hi _ (hq.1.2.2.1 _ h),hq.1.2.2.2⟩
  have hz := active_join hav ho.repr hp.1 hl hi hq.1 hx
    (high_head hf hav ho hc hp hl hr hd hq hx).1
  have hs := spacing_path hp hY hx hy (Nat.le_refl _) (by omega) (by omega)
  have h1 := high_contact hf hav ho hc hp hl hr hd hq hx hy
  have h2 := high_contact hf hav ho hc hp hl hr hd (longest_reverse hq) (x:=y) (y:=x)
    (by simpa using hy) (by simpa using hx)
  rw [List.length_reverse] at h2
  exact contact_contradiction hs hm hlen hd (by omega) (by omega) hz rfl h1 h2

end
end OddForest
