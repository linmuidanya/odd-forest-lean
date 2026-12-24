import OddForest.Nonlow

/-! A nonlow row can survive only when exactly three positions are missing. Two such rows give disjoint stars, a triple and a two-vertex extension of the cycle. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y a : Fin n} {l : Nat}


theorem high_extreme (hf : IsOddLinearForest F) (hav : avoids c F) (ho : Optimal c G)
    (hc : LocalTriples F G) (hp : longestCycle G (allV n) P)
    (hl : P.length+l+2=F.sum) (hr : 2*hubs F+2≤P.length) (hd : 3≤l)
    (hx : highRows F G P x) :
    l=3 ∧ valence G (outside (verts P)) x=2 ∧ 2*valence G (verts P) x=P.length := by
  have h₀ := hf.order
  have ha := (allowance_lower (by omega : 3≤F.length)).2.2 (by omega)
  have h := low_remainder hc x P
  have hz : valence G (highRows F G P) x=0 := by
    apply Nat.eq_zero_of_not_pos
    intro h'
    obtain ⟨y,hy,hxy⟩ := cardPos (S:=contacts G (highRows F G P) x) h'
    exact high_independent hf hav ho hc hp hl hr hd x hx y hy hxy
  have := valence_partition G (verts P) x
  have := spoke_bound hp (x:=x) hx.1
  have := hx.2
  unfold low at this
  omega

theorem no_common_leaf (hp : longestCycle G (allV n) P)
    (hx : x∉P) (hy : y∉P) (hne : x≠y) (ha : a∉P)
    (h₁ : 2*valence G (verts P) x=P.length)
    (h₂ : 2*valence G (verts P) y=P.length)
    (hax : adj G x a) (hay : adj G y a) : False := by
  have hQ := three_out (S:=outside (verts P)) a x y ha hx hy hax (adjSym hay) hne
  have hl := hp.1.1
  have h := (spacing_path hp hQ (x:=x) (y:=y) rfl rfl
    (show 2≤[x,a,y].length from Nat.le_succ _) (by omega) (by decide)).edge.1
  change 2*valence G (verts P) x+valence G (verts P) y≤P.length at h
  omega

theorem high_unique (hf : IsOddLinearForest F) (hav : avoids c F) (ho : Optimal c G)
    (hk : 3∈F) (hc : LocalTriples F G) (hp : longestCycle G (allV n) P)
    (hl : P.length+l+2=F.sum) (hr : 2*hubs F+2≤P.length) (hd : 3≤l) :
    card (highRows F G P)≤1 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨x,y,hx,hy,hxy⟩ := twoIn h
  obtain ⟨hl',hx',hdx⟩ := high_extreme hf hav ho hc hp hl hr hd hx
  obtain ⟨_,hy',hdy⟩ := high_extreme hf hav ho hc hp hl hr hd hy
  have hquiet := high_independent hf hav ho hc hp hl hr hd
  have hm := hp.1.1
  obtain ⟨u,v,hu,hv,hxu,hxv,hne⟩ := twoAdj (Nat.le_of_eq hx'.symm)
  obtain ⟨w,hw,hyw⟩ := cardPos (S:=contacts G (outside (verts P)) y)
    (show 0<valence G (outside (verts P)) y by omega)
  obtain ⟨i,hi,hyi⟩ := cardPos (S:=contacts G (verts P) y)
    (show 0<valence G (verts P) y by omega)
  obtain ⟨Q,hQ,hperm,hf'⟩ := cycleStart hp.1 hi
  have hW := pathPrepend hQ hf' hyi trivial (fun hz => hy.1 (hperm.mem_iff.mpr hz))
  have hR := pathPrepend hW rfl (adjSym hyw) trivial (by
    simp [show w ≠ y from (adjNe hyw).symm,show w∉Q from fun h => hw (hperm.mem_iff.mpr h)])
  have ht := three_out x u v hx.1 hu hv (adjSym hxu) hxv hne
  have hlen := hperm.length_eq
  apply hav;apply repCopy ho.repr
  apply two_pieces hk ht hR _ rfl (by simp;omega)
  intro z hz hz'
  rcases List.mem_cons.mp hz' with he|hz'
  · subst z
    have hxw : ¬adj G x w := fun h => no_common_leaf hp hx.1 hy.1 hxy hw hdx hdy h hyw
    have hwx : w≠x := by rintro rfl;exact hquiet y hy w hx hyw
    simp [verts] at hz
    grind
  rcases List.mem_cons.mp hz' with he|hz'
  · subst z
    have hxy' := hquiet x hx y hy
    simp [verts] at hz
    grind
  exact ht.2.2.1 z hz (hperm.mem_iff.mpr hz')

end
end OddForest
