import Mathlib

namespace ChordalClique

open Finset SimpleGraph

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def value (S : Finset V) (z : ℂ) : ℂ := by
  classical
  exact ∑ T ∈ S.powerset, if G.IsClique (T : Set V) then z ^ T.card else 0

omit [DecidableEq V] in
theorem subset_sum (S : Finset V) (z : ℂ) :
    ∑ T ∈ S.powerset, z ^ T.card = (1 + z) ^ S.card := by
  simpa using (Finset.prod_one_add (f := fun _ : V => z) S).symm

theorem complete_value (S : Finset V) (z : ℂ) (h : G.IsClique (S : Set V)) :
    value G S z = (1 + z)^S.card := by
  classical
  rw [value, ← subset_sum]
  apply sum_congr rfl
  intro T hT
  exact ite_eq_left (h.subset (show (T : Set V) ⊆ S from mem_powerset.mp hT))

theorem insert_value (S : Finset V) (a : V) (ha : a ∉ S) (z : ℂ)
    (hc : G.IsClique (↑(S.filter (G.Adj a)) : Set V)) :
    value G (insert a S) z = value G S z + z * (1 + z)^(S.filter (G.Adj a)).card := by
  classical
  let N := S.filter (G.Adj a)
  have hn : N ⊆ S := filter_subset _ _
  rw [value, value, sum_powerset_insert ha, ← subset_sum, mul_sum]
  congr 1
  change _ = ∑ T ∈ N.powerset, z * z ^ T.card
  have hN : N.powerset = S.powerset.filter (fun T => T ⊆ N) := by
    ext T
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h.trans hn, h⟩, And.right⟩
  rw [hN, sum_filter]
  apply sum_congr rfl
  intro T ht
  have hT := mem_powerset.mp ht
  have haT : a ∉ T := fun h => ha (hT h)
  have iffC : G.IsClique (↑(insert a T) : Set V) ↔ T ⊆ N := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem (by simpa using haT)]
    constructor
    · exact fun h x hx => mem_filter.mpr ⟨hT hx, h.2 x hx⟩
    · intro h
      exact ⟨hc.subset h, fun x hx => (mem_filter.mp (h hx)).2⟩
  simp only [iffC, card_insert_of_notMem haT, pow_succ']

theorem value_univ [Fintype V] (z : ℂ) :
    value G univ z = ∑ k ∈ range (Fintype.card V + 1),
      ((G.cliqueFinset k).card : ℂ) * z^k := by
  classical
  let C := (univ : Finset V).powerset.filter (fun T : Finset V => G.IsClique (T : Set V))
  have bound : ∀ T ∈ C, T.card ∈ range (Fintype.card V + 1) :=
    fun T _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ T))
  have fibers (k : ℕ) : C.filter (fun T => T.card = k) = G.cliqueFinset k := by
    ext T
    simp [C, mem_cliqueFinset_iff, isNClique_iff]
  rw [value, ← sum_filter, ← sum_fiberwise_of_maps_to' bound (fun k => z ^ k)]
  simp [fibers]

end ChordalClique
