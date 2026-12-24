import OddForest.Terminal
import OddForest.TwoMissing

/-! Greedy rooted paths and the exterior edge bound. Peeling low rows avoids a dependence on a star partition. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {x y : Fin n} {l k : Nat} {H A : VSet n}


theorem valence_remove (G : Graph n) (S : VSet n) (x y : Fin n) :
    valence G S y ≤ valence G (without S x) y + 1 := by
  have h := valence_add G (A:=without S x) (B:=S) (fun _ h => h.1) y
  have h' : valence G (diff S (without S x)) y≤1 := by
    apply Nat.le_of_not_gt
    intro he
    obtain ⟨u,v,hu,hv,_,_,hne⟩ := twoAdj he
    exact hne ((Classical.byContradiction (fun hh => hu.2 ⟨hu.1,hh⟩) : u=x).trans
      (Classical.byContradiction (fun hh => hv.2 ⟨hv.1,hh⟩) : v=x).symm)
  omega

theorem path_widen (hh : pathOn G S P) (hi : inside S T) : pathOn G T P :=
  ⟨hh.1, hh.2.1, fun v hv => hi v (hh.2.2.1 v hv), hh.2.2.2⟩

theorem greedy_root (h : ∀ z, S z → k≤valence G S z) (hx : S x) :
    ∃ P, pathOn G S P ∧ P.head?=some x ∧ P.length=k+1 := by
  induction k generalizing S x with
  | zero => exact ⟨[x],pathSingleton G hx,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨y,hy,ha⟩ := cardPos (S:=contacts G S x) (Nat.lt_of_lt_of_le (Nat.succ_pos k) (h _ hx))
    obtain ⟨P,hP,h₁,h₂⟩ := ih (S:=without S x) (x:=y)
      (fun z hz => by
        have := valence_remove G S x z
        have := h z hz.1
        omega) ⟨hy,(adjNe ha).symm⟩
    exact ⟨x::P,pathPrepend (path_widen hP (fun _ h => h.1)) h₁ ha hx
      (fun h => (hP.2.2.1 _ h).2 rfl),rfl,by simp [h₂]⟩

/-- Exterior hypotheses that survive deleting any set of ordinary rows. -/
structure Rim (G : Graph n) (P : WalkList n) (l : Nat) : Prop where
  longest : longestCycle G (allV n) P
  positive : 1≤l
  large : 4≤P.length
  outer : ∀ {S : VSet n}, inside S (outside (verts P)) →
    ∀ Q, cycleOn G S Q → Q.length≤l+1
  rooted : ∀ {S : VSet n} {Q : WalkList n} {x : Fin n}, inside S (outside (verts P)) →
    pathOn G S Q → Q.head?=some x → 0<valence G (verts P) x → Q.length≤l+1

theorem rim_of (hav : avoids c F) (ho : Optimal c G) (hp : longestCycle G (allV n) P)
    (hl : P.length+l+2=F.sum) (h1 : 1≤l) (h4 : 4≤P.length) : Rim G P l :=
  ⟨hp,h1,h4,fun hi => apart_circumference hav ho hp.1 hl hi,
    fun hi hq hh hx => active_join hav ho.repr hp.1 hl hi hq hh hx⟩

theorem Rim.edges (h : Rim G P l) (hi : inside S (outside (verts P))) (hs : 0<card S) :
    2*countIn G S+(l+1)≤(l+1)*card S :=
  egCycleBound (by have := h.positive;omega) hs (h.outer hi)

theorem Rim.peel {S : VSet n} (h : Rim G P l) (hi : inside S (outside (verts P))) (hi' : inside H S)
    (ha : ∀ x, H x → 0<valence G (verts P) x)
    (hd : ∀ y, diff S H y → valence G H y≤1) :
    countIn G S ≤ countIn G H + card (diff S H)*l := by
  by_cases hlow : ∃ y, diff S H y ∧ valence G S y≤l
  · obtain ⟨y,hy,hk⟩ := hlow
    have he := egVertexDelete G S y
    rw [←valence_in G hy.1] at he
    have hi₁ : inside (without S y) (outside (verts P)) := fun _ h => hi _ h.1
    have hi₂ : inside H (without S y) := fun x hx =>
      ⟨hi' _ hx,fun hh => hy.2 (hh ▸ hx)⟩
    have hr := h.peel hi₁ hi₂ ha (fun _ h => hd _ ⟨h.1.1,h.2⟩)
    have hy' := removeOneCard hy.1
    have hc := card_diff hi'
    have hc' := card_diff hi₂
    rw [show card (diff S H)=card (diff (without S y) H)+1 by omega,Nat.succ_mul]
    omega
  have hm : ∀ x, diff S H x → l≤valence G (diff S H) x := by
    intro x hx
    have := hd _ hx
    have := valence_add G hi' x
    have : l<valence G S x := Nat.lt_of_not_ge (fun hh => hlow ⟨x,hx,hh⟩)
    omega
  have hc : size (bipart G H (diff S H)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hzero : card H*0 = 0 := by simp
    rw [←hzero]
    apply cut_le G (fun _ hh hy => hy.2 hh)
    intro a ha'
    apply Nat.le_of_not_gt
    intro he
    obtain ⟨b,hb',hab⟩ := cardPos (S:=contacts G (diff S H) a) he
    obtain ⟨Q,hq,hh,hlen⟩ := greedy_root hm hb'
    have hx : a∉Q := fun h => (hq.2.2.1 _ h).2 ha'
    have hq' := pathPrepend (path_widen hq (T:=S) (fun _ h => h.1)) hh hab (hi' _ ha') hx
    have := h.rooted hi hq' rfl (ha _ ha')
    simp [hlen] at this
    omega
  rw [split_pairs G hi',hc]
  have h₁ := h.positive
  by_cases hv : 0<card (diff S H)
  · have := h.edges (S:=diff S H) (fun _ h => hi _ h.1) hv
    have := Nat.mul_le_mul_right (card (diff S H)) (show l+1≤2*l by omega)
    rw [Nat.mul_assoc,Nat.mul_comm l] at this
    omega
  have := countIn_bound G (diff S H)
  rw [Nat.eq_zero_of_not_pos hv] at this
  have : chooseTwo 0=0 := by decide
  omega
termination_by card S
decreasing_by have := removeOneCard hy.1;omega

end
end OddForest
