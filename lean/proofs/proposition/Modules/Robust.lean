import Elimination

namespace ChordalClique
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Robust (l : ℕ) (S : Finset V) : Prop :=
  ∀ D : Finset V, D.card < l → ∀ P : V → Prop,
    (∀ x ∈ S, x ∉ D → ∀ y ∈ S, y ∉ D → G.Adj x y → P x → P y) →
    ∀ x ∈ S, x ∉ D → ∀ y ∈ S, y ∉ D → P x → P y

theorem propagate {W : Type} {H : SimpleGraph W} (P : W → Prop)
    (step : ∀ x y, H.Adj x y → P x → P y)
    {x y : W} (p : H.Walk x y) : P x → P y := by
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hx => ih (step _ _ h hx)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem robust_univ [Fintype V] {l : ℕ}
    (hc : ∀ D : Finset V, D.card < l → (G.induce {v : V | v ∉ D}).Connected) :
    Robust G l univ := by
  intro D hD P step x _ hx y _ hy
  obtain ⟨p⟩ := (hc D hD) ⟨x, hx⟩ ⟨y, hy⟩
  exact propagate (fun t => P t.val)
    (fun u v h => step u.val (mem_univ _) u.property v.val (mem_univ _) v.property h) p

theorem robust_remove {l : ℕ} {S : Finset V} {a : V}
    (ha : a ∉ S) (h : Robust G l (insert a S))
    (hc : G.IsClique (↑(S.filter (G.Adj a)) : Set V)) : Robust G l S := by
  intro D hD P step x hx dx y hy dy px
  let Q := fun t => if t = a then ∀ v ∈ S, v ∉ D → G.Adj a v → P v else P t
  have lift : ∀ u ∈ insert a S, u ∉ D → ∀ v ∈ insert a S, v ∉ D →
      G.Adj u v → Q u → Q v := by
    intro u hu0 du v hv0 dv huv pu
    rcases mem_insert.mp hu0 with rfl | hu
    · have hv' := mem_of_mem_insert_of_ne hv0 huv.ne.symm
      simp only [Q, ite_true] at pu
      simpa [Q, huv.ne.symm] using pu v hv' dv huv
    have hne : u ≠ a := ne_of_mem_of_not_mem hu ha
    have p : P u := by simpa [Q, hne] using pu
    rcases mem_insert.mp hv0 with rfl | hv
    · simp only [Q, ite_true]
      intro w hw dw hw'
      by_cases e : u = w
      · exact e ▸ p
      exact step u hu du w hw dw (hc (mem_filter.mpr ⟨hu, huv.symm⟩)
        (mem_filter.mpr ⟨hw,hw'⟩) e) p
    simpa [Q, ne_of_mem_of_not_mem hv ha] using step u hu du v hv dv huv p
  have qx : Q x := by simpa [Q, ne_of_mem_of_not_mem hx ha] using px
  have qy := h D hD Q lift x (mem_insert_of_mem hx) dx y (mem_insert_of_mem hy) dy qx
  simpa [Q, ne_of_mem_of_not_mem hy ha] using qy

end ChordalClique
