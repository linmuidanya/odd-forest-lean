import OddForest.Spanning

/-! A triple forces the spokes at circumference N−2 to have distinct, nonconsecutive roots. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {a x y : Fin n}


theorem count_cut_list (G : Graph n) (hd : apart (verts P) T) (hp : P.Nodup) :
    size (bipart G (verts P) T) = (P.map (valence G T)).sum := by
  induction P with
  | nil =>
    have := bipartMax G hd
    rw [cardList hp] at this
    simp at this
    simpa using this
  | cons x P ih =>
    obtain ⟨hx,hp'⟩ := List.nodup_cons.mp hp
    have h : without (verts (x::P)) x = verts P := by
      funext a
      simp [without,verts]
      grind
    rw [fklvSplit G hd (x:=x) (by simp [verts]),h,
      ih (fun a ha => hd a (List.mem_cons_of_mem x ha)) hp',List.map_cons,List.sum_cons,Nat.add_comm]
    rfl

theorem threePath (ha : adj G x a) (hb : adj G a y) (hxy : x ≠ y) :
    pathOn G (allV n) [x,a,y] := by
  have h1 := adjNe ha
  have h2 := adjNe hb
  exact pathPrepend (pathPrepend (pathSingleton G (x:=y) trivial) rfl hb trivial (by simp [h2]))
    rfl ha trivial (by simp [h1,hxy])

theorem triple_distinct (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum) (ha : a ∈ P) :
    valence G (outside (verts P)) a ≤ 1 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨x,y,hx,hy,ha',hb,hxy⟩ := twoAdj h
  have h1 := threePath (adjSym ha') hb hxy
  obtain ⟨Q,hq,he,hstart⟩ := cycleStart hp ha
  have hlen := he.length_eq
  have hmin := hp.1
  cases Q with
  | nil => contradiction
  | cons r Q =>
    obtain rfl := Option.some.inj hstart
    rw [List.length_cons] at hlen
    have ht := kpRight (A:=[r]) (B:=Q) hq (by intro hh;subst Q;simp at hlen;omega)
    apply hav
    apply repCopy hr
    apply two_pieces hk h1 ht _ rfl (by omega)
    intro z hz hz'
    have hP : z ∈ P := he.mem_iff.mpr (List.mem_cons_of_mem _ hz')
    have hn := (List.nodup_cons.mp hq.2.1).1
    change z ∈ [x,r,y] at hz
    rcases List.mem_cons.mp hz with h|h
    · subst z;exact hx hP
    rcases List.mem_cons.mp h with h|h
    · subst z;exact hn hz'
    obtain rfl := List.mem_singleton.mp h
    exact hy hP

theorem attach_ends (hq : pathOn G (allV n) Q) {a b : Fin n} (ha : Q.head?=some a)
    (hb : Q.getLast?=some b) (hx : x ∉ Q) (hy : y ∉ Q)
    (h1 : adj G x a) (h2 : adj G b y) (hne : x ≠ y) :
    pathOn G (allV n) (x::(Q++[y])) := by
  apply pathPrepend (pathSnoc hq hb h2 trivial hy) (x:=a) _ h1 trivial
  · simp [hx,hne]
  simp [List.head?_append,ha]

theorem triple_pair (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : longestCycle G (allV n) P) (hl : P.length+2=F.sum)
    {e : Edge n} (he : cycleGraph P e) :
    valence G (outside (verts P)) e.val.1 + valence G (outside (verts P)) e.val.2 ≤ 1 := by
  have h := CycleBound.endsCycle he
  have h1 := triple_distinct hav hr hk hp.1 hl h.1
  have h2 := triple_distinct hav hr hk hp.1 hl h.2
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨x,hx,ha⟩ := cardPos (S:=fun z => outside (verts P) z ∧ adj G e.val.1 z)
    (show 0 < valence G (outside (verts P)) e.val.1 by omega)
  obtain ⟨y,hy,hb⟩ := cardPos (S:=fun z => outside (verts P) z ∧ adj G e.val.2 z)
    (show 0 < valence G (outside (verts P)) e.val.2 by omega)
  have hne : x ≠ y := by
    intro hxy; subst y
    obtain ⟨Q,hq,hperm⟩ := insertCycle hp.1 hx he (adjSym ha) (adjSym hb)
    have := hp.2 _ hq
    have := hperm.length_eq
    simp only [List.length_cons] at *
    omega
  obtain ⟨Q,a,b,hq,hperm,hf,hlast,hbe⟩ := openAtEdge hp.1 he
  have hlen := hperm.length_eq
  have hx' : x ∉ Q := fun h => hx (hperm.mem_iff.mpr h)
  have hy' : y ∉ Q := fun h => hy (hperm.mem_iff.mpr h)
  rcases pairVertices hbe with ⟨h1',h2'⟩|⟨h1',h2'⟩
  · rw [h1'] at ha;rw [h2'] at hb
    have := path_short hav hr (by omega) (attach_ends hq hf hlast hy' hx' (adjSym hb) ha hne.symm)
    simp at this
    omega
  rw [h1'] at ha;rw [h2'] at hb
  have := path_short hav hr (by omega) (attach_ends hq hf hlast hx' hy' (adjSym ha) hb hne)
  simp at this
  omega

theorem triple_cut (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : longestCycle G (allV n) P) (hl : P.length+2=F.sum) :
    2*size (bipart G (outside (verts P)) (verts P)) ≤ P.length := by
  have hd : apart (verts P) (outside (verts P)) := fun _ h h' => h' h
  rw [bipartFlip,count_cut_list G hd hp.1.2.1]
  simpa using CycleBound.pairCap (w:=valence G (outside (verts P))) (D:=1)
    hp.1 (fun _ h => triple_pair hav hr hk hp hl h)

theorem exterior_triple_short (hav : avoids c F) (hr : rep c G) (hk : 3 ∈ F)
    (hp : cycleOn G (allV n) P) (hl : P.length+2=F.sum) :
    2*countIn G (outside (verts P)) ≤ card (outside (verts P)) := by
  have h : pathOn G (verts P) P := ⟨(openCycle hp).1.1,hp.2.1,fun _ hx => hx,(openCycle hp).1.2.2.2⟩
  have hm := hp.1
  obtain ⟨Q,hQ,he⟩ := pathLengthDown h (show 0<P.length-1 by omega) (by omega)
  have h' : ∀ A, pathOn G (outside (verts P)) A → A.length ≤ 2 := by
    intro A ha
    apply Nat.le_of_not_gt;intro ht
    obtain ⟨U,hu,hu'⟩ := pathLengthDown ha (show 0<3 by decide) ht
    exact hav (repCopy hr (two_pieces hk hu hQ
      (fun x hx hy => hu.2.2.1 x hx (hQ.2.2.1 x hy)) hu' (by omega)))
  have := egPathBound h'
  omega

/-- At b=2,q=3 the non-strict comparison is tight, but c is odd. -/
theorem terminal_slope {b q k s : Nat} (hb : 2≤b) (hq : q≤b+1) (hk : k=2*b+q)
    (hn : k+2 ≤ n) (hc : chooseTwo k+2 ≤ s) (hl : cover b n+2 ≤ s) :
    n+6 < 2*k + 2*(s-chooseTwo k) + k%2 := by
  have h0 : q*q ≤ b*b+b+q := by
    have h := Nat.mul_le_mul_left q hq
    have h' := Nat.mul_le_mul_right b hq
    rw [Nat.mul_add,Nat.mul_one] at h
    rw [Nat.add_mul,Nat.one_mul] at h'
    omega
  have h2 : 3*b*b+q < 3*b+q*q+1 → b=2 ∧ q=3 := by
    rw [Nat.mul_assoc]
    intro h
    by_cases hh : 3 ≤ b
    · have := Nat.mul_le_mul_right b hh; omega
    have he : b=2 := by omega
    subst b
    have hq' : q≤2 ∨ q=3 := by omega
    rcases hq' with hq'|rfl
    · have := Nat.mul_le_mul hq' hq'
      omega
    exact ⟨rfl,rfl⟩
  have hs : 3*b+q*q+1 ≤ 3*b*b+q+b*(k%2) := by
    by_cases h : 3*b*b+q < 3*b+q*q+1
    · obtain ⟨rfl,rfl⟩ := h2 h;subst k;decide
    omega
  let a := s-chooseTwo k
  have ha : a ≥ 2 := by unfold a; omega
  have ha' : s=chooseTwo k+a := by unfold a;omega
  change n+6 < 2*k+2*a+k%2
  apply Nat.lt_of_not_ge
  intro h
  have hle := Nat.mul_le_mul_left b h
  have haa := Nat.mul_le_mul_left (2*b-1) ha
  have hb' := Nat.sub_add_cancel (by omega : 1 ≤ 2*b)
  have hzero := cover_count (show b ≤ n by omega)
  have h1 := twiceChoose k
  have h2 := twiceChoose (b+1)
  have aux : 3*b*b+q+2*(b*(k%2))+2*((2*b-1)*a)+2*(b*(n+6))+2*s =
      3*b+q*q+4*(2*b-1)+2*(b*(2*k+2*a+k%2))+2*(cover b n+2) := by
    clear hb hq hn hc hl h0 hs ha h hle haa
    grind
  rw [Nat.mul_comm (2*b-1) 2] at haa
  omega

theorem triple_not_last (hf : IsOddLinearForest F) (hb : 2 ≤ hubs F)
    (hn : F.sum≤n) (hav : avoids c F) (hr : rep c G) (he : UsesColors c=forcing F n)
    (hk : 3 ∈ F) (hp : longestCycle G (allV n) P) : P.length+2 ≠ F.sum := by
  intro hl
  have h0 := hf.order
  have hq := hf.1
  have hs := (repSize hr).trans he
  have hc := clique_step hs
  rw [show F.sum-2=P.length by omega] at hc
  have hw := cardOutside (verts P)
  have hm := cardList hp.1.2.1
  rw [hm] at hw
  have h1 := dense_obstruction (S:=verts P) hav hr hn he (by omega) (by omega)
  have h2 := triple_cut hav hr hk hp hl
  have h3 := exterior_triple_short hav hr hk hp.1 hl
  have h4 := cycle_accounts G hp.1
  have h5 := terminal_slope hb hf.minHubs (by omega) (by omega) hc (cover_step hs)
  omega

/-- Complete classification for a triple and a longer odd path at every host. -/
theorem two_odd_with_triple (hf : IsOddLinearForest F) (hq : F.length=2)
    (hk : 3 ∈ F) (hl : 6 < F.sum) (hn : F.sum≤n) :
    antiRamsey n F = target F n := by
  have h := hf.order
  have hb : 2 ≤ hubs F := by omega
  apply (exact_iff hf hn).2
  intro c he
  apply Classical.byContradiction
  intro hav
  obtain ⟨G,ho⟩ := optimal_exists c
  have hs := (repSize ho.repr).trans he
  obtain ⟨P,hp⟩ := cycle_exists hf hn hs hb
  have := cycle_range hf hn (.inl (by omega)) hav ho hs hp
  exact triple_not_last hf hb hn hav ho.repr he hk hp (by omega)

end
end OddForest
