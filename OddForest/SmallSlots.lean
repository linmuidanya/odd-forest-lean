import OddForest.Positions

/-! Local consequences of a failed assignment within the minimum-degree range. -/
namespace OddForest
open EvenForest Classical
noncomputable section
variable {n : Nat} {F : List Nat} {c : Coloring n} {G : Graph n} {P Q : WalkList n} {S T : VSet n} {H X U V : VSet n} {L D R : WalkList n} {x y z : Fin n} {a b ρ : Nat} {slots blocks : List (WalkList n)} {q : Nat} {f : Fin n → Nat} {I : VSet slots.length} {i : Fin slots.length}


theorem Blocked.one (hb : Blocked G U slots I V) (hi : I i) (he : slots.get i=[x]) : valence G U x<card I := by
  have ht : inside (contacts G U x) (diff U V) := by
    intro y hy
    refine ⟨hy.1,fun hv => hb.clash i hi y hv ?_⟩
    intro z hz
    rw [he] at hz
    obtain rfl := List.mem_singleton.mp hz
    exact adjSym hy.2
  have := card_diff hb.part
  have hc : valence G U x≤card (diff U V) := cardMono ht
  have := hb.many
  omega

theorem Blocked.two (hb : Blocked G U slots I V)
    (hi : I i) (he : slots.get i=[x,y]) : card U+1≤card I+width G U x+width G U y := by
  have hw := card_meet V (holes G U x)
  have h₁ := cardMono (fun _ h => h.2 : inside (meet V (holes G U x)) (holes G U x))
  have h₂ : inside (diff V (holes G U x)) (holes G U y) := by
    intro v hv
    have hx := hb.part v hv.1
    have he' : adj G v x := Classical.byContradiction (fun e => hv.2 ⟨hx,fun hu => e (adjSym hu)⟩)
    refine ⟨hx,fun e => hb.clash i hi v hv.1 ?_⟩
    intro z hz
    rw [he] at hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact he'
    obtain rfl := List.mem_singleton.mp hz
    exact adjSym e
  have := cardMono h₂
  have := hb.many
  unfold width
  omega

structure GapWitness (G : Graph n) (H X : VSet n) (D L : WalkList n) (a ρ : Nat) : Prop where
  witness : ∃ x y, L=[x,y] ∧ x≠y ∧ H x ∧ H y ∧ D.length≤D.idxOf x+D.idxOf y+1 ∧
    ρ≤width G X x ∧ ρ≤width G X y ∧ a≤width G X x+width G X y

theorem Blocked.localGap (hb : Blocked G U slots I V) (hp : Positions H D q slots)
    (hu : inside U X) (hm : ∀ v,H v → card I+ρ≤valence G U v+1)
    (hr : 1≤ρ) (ha : a+card I=card U+1) (hi : I i) :
    2*ρ≤a ∧ GapWitness G H X D (slots.get i) a ρ := by
  rcases hp.form i with ⟨v,hv⟩|⟨v,w,he,hs,hne⟩
  · have h₁ := hm v (hp.basic.inside i v (by rw [hv];simp))
    have h₂ := hb.one hi hv
    omega
  have hv := hp.basic.inside i v (by rw [he];simp)
  have hw := hp.basic.inside i w (by rw [he];simp)
  have h₁ := hm v hv
  have h₂ := hm w hw
  have h₃ := width_sum G U v
  have h₄ := width_sum G U w
  have h₅ := hb.two hi he
  have h₆ := width_mono G hu v
  have h₇ := width_mono G hu w
  exact ⟨by omega,⟨v,w,he,hne,hv,hw,hs,by omega,by omega,by omega⟩⟩

def excessWidth (G : Graph n) (X : VSet n) (ρ : Nat) (v : Fin n) := width G X v-ρ

theorem GapWitness.paid (h : GapWitness G H X D L a ρ) :
    a-2*ρ≤slotLoad (excessWidth G X ρ) L := by
  obtain ⟨v,w,rfl,_,_,_,_,_,_,_⟩ := h.witness
  simp [slotLoad,excessWidth]
  omega

theorem GapWitness.once (h : GapWitness G H X D L a ρ) :
    a-2*ρ≤mass H (excessWidth G X ρ) := by
  obtain ⟨v,w,_,hne,hv,hw,_,h₁,h₂,h₃⟩ := h.witness
  rw [mass_remove _ hv,mass_remove _ (show without H v w from ⟨hw,hne.symm⟩)]
  unfold excessWidth
  omega

theorem excess_total (G : Graph n) (H X : VSet n) (ρ : Nat) :
    card (heavy G H X ρ)*ρ+mass H (excessWidth G X ρ)≤mass H (width G X) := by
  have hm := mass_le_of (A:=H) (f:=fun v => ρ*tag (heavy G H X ρ) v + excessWidth G X ρ v)
    (g:=width G X) (by
      intro v hv
      unfold tag heavy excessWidth
      by_cases h : ρ≤width G X v <;> simp [hv,h] <;> omega)
  rw [mass_add (g:=fun v => ρ*tag (heavy G H X ρ) v) (h:=excessWidth G X ρ)
    (fun _ _ => rfl),mass_scale] at hm
  have he := mass_mono (tag (heavy G H X ρ))
    (fun _ h => h.1 : inside (heavy G H X ρ) H)
  rw [mass_eq (g:=fun _ => 1) (fun v h => by simp [tag,h]),mass_const,Nat.mul_one] at he
  have := Nat.mul_le_mul_left ρ he
  rw [Nat.mul_comm]
  omega


theorem mass_bill (G : Graph n) (hd : apart H X) : mass H (width G X) ≤ bill G H X := by
  have he := mass_complement (A:=H) (f:=width G X) (g:=valence G X) (fun y _ => width_sum G X y)
  rw [cross_total,←mass_cut G (fun v hx hh => hd v hh hx),Nat.mul_comm] at he
  have hc := cutMiss_eq G (fun v hx hh => hd v hh hx : apart X H)
  unfold bill
  omega

theorem Positions.ordered (hp : Positions H D q slots) (hk : Ranked G H X D)
    (hd : apart H X) (hj : 1≤card I)
    (hw : ∀ i,I i → GapWitness G H X D (slots.get i) a ρ) :
    card I+q≤card H ∧
      ρ*(card H+card I)+max 2 (card I)*(a-2*ρ)≤2*bill G H X := by
  have h₁ := hp.inner (I:=I) (by
    intro i hi
    obtain ⟨_,_,he,_⟩ := (hw i hi).witness
    rw [he]; exact Nat.le_refl _)
  obtain ⟨B,hB,hf⟩ := hk.middle ρ
  have hb := hp.band (U:=B) (I:=I) (by
    intro i hi
    obtain ⟨v,w,he,_,hv,hw,hs,hu,hz,_⟩ := (hw i hi).witness
    exact ⟨v,w,he,hf _ _ hv hw hs hu hz⟩)
  have hm := Nat.mul_le_mul_left ρ
    (show card H+card I≤2*card (heavy G H X ρ) by omega)
  rw [Nat.mul_left_comm,Nat.mul_comm ρ (card _)] at hm
  have he := excess_total G H X ρ
  have hh := mass_bill G hd
  have h₂ : max 2 (card I)*(a-2*ρ)≤2*mass H (excessWidth G X ρ) := by
    by_cases hi : 2≤card I
    · rw [Nat.max_eq_right hi]
      exact hp.budget _ (fun i h => (hw i h).paid)
    obtain ⟨i,hi'⟩ := cardPos (show 0<card I by omega)
    rw [Nat.max_eq_left (by omega)]
    exact Nat.mul_le_mul_left _ (hw i hi').once
  exact ⟨h₁,by omega⟩

end
end OddForest
