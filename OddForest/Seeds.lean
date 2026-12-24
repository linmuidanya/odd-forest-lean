import OddForest.Billing

/-! Actual rainbow starting triples, including the one-color exchange for a matching exterior. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {B O H X K : VSet n} {x y z : Fin n} {b l t : Nat} {q Z : Nat} {U : VSet n}


open EvenForest.CycleBound

def tips (G : Graph n) (X : VSet n) : VSet n := fun z =>
  X z ∧ ∃ u v, X u ∧ X v ∧ adj G u v ∧ adj G v z ∧ u≠z

theorem tips_bound (hx : X x) (hd : 2≤valence G X x) :
    valence G X x≤card (tips G X) := by
  obtain ⟨a,b,ha,hb,ea,eb,hab⟩ := twoAdj hd
  apply cardMono
  intro z hz
  refine ⟨hz.1,?_⟩
  by_cases h : a=z
  · exact ⟨b,x,hb,hx,adjSym eb,hz.2,by grind⟩
  exact ⟨a,x,ha,hx,adjSym ea,hz.2,h⟩

theorem tip_entry (hx : inside U H) (hd : apart H X)
    (hc : cutMiss G H X < card U*card (tips G X)) :
    ∃ v z, U v ∧ tips G X z ∧ adj G z v := by
  apply Classical.byContradiction
  intro hn
  have hi : inside (tips G X) X := fun _ h => h.1
  have hm := mass_ge (S:=tips G X) (p:=card U) (f:=width G H) (by
    intro z hz
    apply cardMono
    exact fun v hv => ⟨hx _ hv,fun e => hn ⟨v,z,hv,hz,e⟩⟩)
  have hh := sub_width G (fun v hv hr => hd v hr hv) hi
  rw [Nat.mul_comm] at hm
  omega

theorem Ready.seed (h : Ready G H X q Z) (hu : inside U H) (hc : Z≤card U)
    (hp : 0<card (tips G X)) :
    ∃ v z, U v ∧ tips G X z ∧ adj G z v := by
  obtain ⟨K,hK,hi,hq⟩ := h.covered
  have he := covered_edges hi hq (p:=card (tips G X)) (fun z hz => by
    by_cases hd : 2≤valence G X z
    · exact tips_bound (hi _ hz) hd
    omega)
  apply tip_entry hu h.apartHX
  have hm := Nat.mul_le_mul_right (card (tips G X)) hc
  rw [hK] at he
  have hh := h.abundant
  unfold bill at hh
  omega

theorem Ready.sparse (h : Ready G H X q Z) (hp : ¬0<card (tips G X)) :
    cutMiss G H X+2≤Z ∧ ∀ y, X y → valence G X y≤1 := by
  have hw : ∀ y, X y → valence G X y≤1 := by
    intro y hy
    by_cases hh : 2≤valence G X y
    · have := tips_bound hy hh
      omega
    omega
  obtain ⟨K,hK,hi,hq⟩ := h.covered
  have he := covered_edges hi hq (fun y hy => hw y (hi _ hy))
  rw [hK,Nat.mul_one] at he
  have hh := h.abundant
  unfold bill at hh
  exact ⟨by omega,hw⟩

theorem switch_cut (hr : rainbow c G) (hd : apart H X) (e : Edge n) :
    cutMiss (swapIn c G e) H X≤cutMiss G H X+1 := by
  have hh : size (bipart G X H) ≤ size (bipart (swapIn c G e) X H)+1 :=
    swapSize hr (fun f => (X f.val.1 ∧ H f.val.2) ∨ (H f.val.1 ∧ X f.val.2)) e
  have h₁ := cutMiss_eq G (fun v hv hw => hd v hw hv : apart X H)
  have h₂ := cutMiss_eq (swapIn c G e) (fun v hv hw => hd v hw hv : apart X H)
  omega

theorem exterior_switch (hr : rainbow c G) (hs : 2≤countIn G X)
    (hm : ∀ y, X y → valence G X y≤1) :
    ∃ e, ∃ z, tips (swapIn c G e) X z := by
  obtain ⟨u,v,hu,hv,uv⟩ := exterior_exists (show 0<countIn G X by omega)
  have h₁ := excise_exact G hu
  have h₂ := hm u hu
  obtain ⟨z,w,⟨hz,hzu⟩,⟨hw,hwu⟩,zw⟩ := exterior_exists
    (show 0<countIn G (without X u) by omega)
  have hvz : v≠z := by
    intro he
    subst z
    have h₃ := valence_pos (G:=G) (S:=without X u) ⟨hw,hwu⟩ zw
    have h₄ := hm v hv
    have hc := removeOneCard (show contacts G X v u from ⟨hu,adjSym uv⟩)
    have hd : valence G (without X u) v≤card (without (contacts G X v) u) :=
      cardMono (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
    change card (contacts G X v) ≤ 1 at h₄
    omega
  obtain ⟨e,he⟩ := getEdge (Ne.symm hzu)
  obtain ⟨f,hf,hf'⟩ := uv
  obtain ⟨g,hg,hg'⟩ := zw
  have hz' : adj (swapIn c G e) u z := ⟨_,he,.inl rfl⟩
  by_cases hc : c f=c e
  · have hne : c g≠c e := by
      intro heq
      obtain rfl := repInject hr hf' hg' (hc.trans heq.symm)
      have := pairVertices hf
      have := pairVertices hg
      grind
    exact ⟨e,w,hw,u,z,hu,hz,hz',⟨g,hg,.inr ⟨hg',hne⟩⟩,Ne.symm hwu⟩
  exact ⟨e,z,hz,v,u,hv,hu,adjSym ⟨f,hf,.inr ⟨hf',hc⟩⟩,hz',hvz⟩


theorem Ready.start (h : Ready G H X q Z) (hr : rainbow c G)
    (hi : inside U H) (hc : Z≤card U) :
    ∃ G' v z, rainbow c G' ∧ U v ∧ tips G' X z ∧ adj G' z v ∧
      (G'=G ∨ cutMiss G' H X<Z) := by
  by_cases hp : 0<card (tips G X)
  · obtain ⟨v,z,hv,hz,he⟩ := h.seed hi hc hp
    exact ⟨G,v,z,hr,hv,hz,he,.inl rfl⟩
  obtain ⟨hs,hm⟩ := h.sparse hp
  have he := h.abundant
  obtain ⟨e,z,hz⟩ := exterior_switch hr (by omega : 2≤countIn G X) hm
  have h₀ := switch_cut hr h.apartHX e
  have hl : cutMiss (swapIn c G e) H X<Z := by omega
  have ht := removeOneCard hz
  have hu : cutMiss (swapIn c G e) H X<card U*card (tips (swapIn c G e) X) := by
    have := Nat.mul_le_mul_left (card U) (show 1≤card (tips (swapIn c G e) X) by omega)
    omega
  obtain ⟨u,w,h₁,h₂,h₃⟩ := tip_entry hi h.apartHX hu
  exact ⟨_,u,w,rainbowSwap hr e,h₁,h₂,h₃,.inr hl⟩

theorem tight_slots {slots : List (WalkList n)} (hd : apart H X)
    (hi : inside U X) (hs : SlotPlan H slots) (hl : slots.length≤card U)
    (he : 2*cutMiss G H X < card U) : Assignable G U slots := by
  apply assignment
  intro I V h
  have ht := h.pos
  have hn := h.many
  have hv := cardOutside I
  have hm := slot_product hn ht (by omega)
  have hw := (h.loss hs (fun v hu hh => hd v hh (hi v hu))).2
  have ht₁ := sub_width G (fun v hx hh => hd v hh hx : apart X H) hi
  rw [mass_width G (fun v hu hh => hd v hh (hi v hu) : apart U H)] at ht₁
  omega

end
end OddForest
