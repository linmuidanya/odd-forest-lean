import OddForest.MatchWeight
import OddForest.Near

/-! At circumference N−4, every exterior triple must meet every active exterior vertex. Two active vertices substantially tighten the exterior edge budget. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y z : Fin n} {A B : VSet n} {d : Nat}


theorem window_two (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (he : size G=forcing F n) (hp : cycleOn G (allV n) P)
    (hl : P.length+4=F.sum) :
    let Y := outside (verts P)
    let t := size (bipart G Y (verts P))
    let e := countIn G Y
    let ξ := size G-chooseTwo (F.sum-2)-2
    2*t+2*e = 4*P.length+6+2*missing G (verts P)+2*ξ ∧
    2*card Y ≤ 2*P.length+4+ξ := by
  have hb : 2≤hubs F := by have := hf.minHubs;omega
  have hh := hf.order
  have hc := clique_step he
  have hs := scaled_order hf.pos hf.minHubs (by omega) hc (cover_step he) hb
  have ht := cycle_accounts G hp
  have h := cardOutside (verts P)
  rw [cardList hp.2.1] at h
  rw [show F.sum-2=P.length+1+1 by omega,nextChoose,nextChoose] at hc hs ⊢
  dsimp only
  omega

theorem exterior_pair_meet (hav : avoids c F) (hr : rep c G) (hk : 3∈F)
    (hp : cycleOn G (allV n) P) (hl : P.length+4=F.sum)
    (ht : pathOn G (outside (verts P)) Q) (hQ : Q.length=3)
    (hx : x∉P) (ha : 0<valence G (verts P) x) : x∈Q := by
  obtain ⟨u,hu,hxu⟩ := cardPos (S:=contacts G (verts P) x) ha
  obtain ⟨L,hL,hperm,hh⟩ := cycleStart hp hu
  have hln := hperm.length_eq
  have hR := pathPrepend hL hh hxu trivial (fun h => hx (hperm.mem_iff.mpr h))
  apply Classical.byContradiction
  intro h
  apply hav;apply repCopy hr
  apply two_pieces hk ht hR _ hQ (by simp;omega)
  intro a haQ ha'
  rcases List.mem_cons.mp ha' with rfl|ha'
  · exact h haQ
  exact ht.2.2.1 a haQ (hperm.mem_iff.mpr ha')

theorem three_out (x y z : Fin n) (hx : S x) (hy : S y) (hz : S z)
    (h : adj G y x) (h' : adj G x z) (hne : y≠z) :
    pathOn G S [y,x,z] :=
  pathPrepend (edge_on h' hx hz) rfl h hy (by simp [adjNe h,hne])

theorem without_active (hav : avoids c F) (hr : rep c G) (hk : 3∈F)
    (hp : cycleOn G (allV n) P) (hl : P.length+4=F.sum)
    (hx : x∉P) (ha : 0<valence G (verts P) x) :
    ∀ y, without (outside (verts P)) x y →
      valence G (without (outside (verts P)) x) y ≤ 1 := by
  intro y hy
  apply Nat.le_of_not_gt;intro h
  obtain ⟨u,v,hu,hv,hu',hv',hne⟩ := twoAdj h
  have ht' := three_out y u v hy.1 hu.1 hv.1 (adjSym hu') hv' hne
  have h0 := exterior_pair_meet hav hr hk hp hl ht' rfl hx ha
  simp at h0
  have := hu.2;have := hy.2;have := hv.2
  grind


theorem active_count (G : Graph n) (hd : apart S T)
    (h : ∀ a, S a → valence G T a ≤ d) (hb : inside A S)
    (ha : ∀ a, S a → 0<valence G T a → A a) :
    size (bipart G S T) ≤ card A*d := by
  rw [mass_cut G hd,mass_diff _ hb]
  have hm := mass_le (f:=valence G T) (d:=0) (A:=diff S A)
    (fun x hx => Nat.le_of_not_gt (fun h' => hx.2 (ha x hx.1 h')))
  have hn := mass_le (A:=A) (d:=d) (f:=valence G T) (fun a h' => h _ (hb a h'))
  omega

theorem two_matching (hf : IsOddLinearForest F) (hq : 3≤F.length)
    (hav : avoids c F) (ho : Optimal c G) (he : size G=forcing F n) (hk : 3∈F)
    (ht : TopSpoke G P x) (hl : P.length+4=F.sum) :
    ∀ v, outside (verts P) v → valence G (outside (verts P)) v ≤ 1 := by
  intro v hv
  apply Nat.le_of_not_gt;intro h
  obtain ⟨u,w,hu,hw,hu',hw',hne⟩ := twoAdj h
  have hQ := three_out v u w hv hu hw (adjSym hu') hw' hne
  let Y := outside (verts P)
  let A : VSet n := fun a => Y a ∧ 0<valence G (verts P) a
  let p := valence G (verts P) x
  have hp := ht.longest.1
  have hpos := hp.1
  have hL : 2*p≤P.length := ht.ends.spaced
  have hA : inside A (verts [u,v,w]) :=
    fun a ha => exterior_pair_meet hav ho.repr hk hp hl hQ rfl ha.1 ha.2
  have hN := cardMono hA
  rw [cardList hQ.2.1,show [u,v,w].length=3 by rfl] at hN
  have hD := active_count G (A:=A) (S:=Y) (T:=verts P) (d:=p)
    (fun _ h h' => h h') (ht.best _ hp rfl) (fun _ h => h.1) (fun _ h h' => ⟨h,h'⟩)
  obtain ⟨hs,hc⟩ := window_two hf hq he hp hl
  change 2*card Y ≤ _ at hc
  change 2*size (bipart G Y (verts P)) + 2*countIn G Y = _ at hs
  by_cases hactive : card A ≤ 1
  · have hh := Nat.mul_le_mul_right p hactive
    rw [Nat.one_mul] at hh
    have hy : 0<card Y := by have := valence_ub G hv;unfold Y;omega
    have hb := egCycleBound (G:=G) (S:=Y) (k:=3) (by decide) hy (by
      intro L hL
      have := disjoint_cycles hav ho (by omega) hp
        (show cycleOn G (allV n) L from ⟨hL.1,hL.2.1,fun _ _ => trivial,hL.2.2.2⟩)
        (fun z hz => hL.2.2.1 z hz)
      omega)
    omega
  obtain ⟨a,b,ha,hb,hab⟩ := twoIn (S:=A) (by omega)
  have ha' := without_active hav ho.repr hk hp hl ha.1 ha.2
  have hb' := without_active hav ho.repr hk hp hl hb.1 hb.2
  have hmat := bounded_edges ha'
  have hdeg := hb' a ⟨ha.1,hab⟩
  have hd : valence G Y a ≤ 2 := by
    have hu := valence_cover G Y (without Y b) a
    have := card_diff (A:=Y) (B:=without Y b) (fun _ h => h.1)
    have := removeOneCard (X:=Y) hb.1
    change valence G (without Y b) a ≤ 1 at hdeg
    omega
  have hh := Nat.mul_le_mul_right p hN
  have hca := removeOneCard (X:=Y) ha.1
  have hce := vertex_charge G (S:=Y) ha.1
  change 2*countIn G (without Y a) ≤ card (without Y a)*1 at hmat
  omega

end
end OddForest
