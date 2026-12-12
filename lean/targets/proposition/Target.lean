import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ),
    0 < l →
    l < Fintype.card V →
    (∀ S : Finset V, S.card < l → (G.induce {v : V | v ∉ S}).Connected) →
    (∀ (n : ℕ), 4 ≤ n → ∀ vertices : Fin n → V,
      Function.Injective vertices →
      (∀ i j : Fin n, G.Adj (vertices i) (vertices j) ↔
        (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) → False) →
    G.CliqueFree (l + 3) →
    ∀ z : ℂ,
      (Finset.sum (Finset.range (Fintype.card V + 1))
        (fun k => ((G.cliqueFinset k).card : ℂ) * z ^ k)) = 0 → z.im = 0
