import Robust

namespace ChordalClique
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_lower {l : ℕ} {S : Finset V} (hr : Robust G l S)
    (hs : l < S.card) {a : V} (ha : a ∈ S) : l ≤ (S.filter (G.Adj a)).card := by
  let D := S.filter (G.Adj a)
  by_contra! h
  have hd : D.card < l := h
  have hna : a ∉ D := by simp [D]
  have hsub : S ⊆ insert a D := by
    intro y hy
    by_cases dy : y ∈ D
    · exact mem_insert_of_mem dy
    have step : ∀ u ∈ S, u ∉ D → ∀ v ∈ S, v ∉ D → G.Adj u v → a = u → a = v := by
      intro u _ _ v hv dv huv e
      exact (dv (mem_filter.mpr ⟨hv, e.symm ▸ huv⟩)).elim
    exact mem_insert.mpr (Or.inl (hr D hd (fun u => a = u) step a ha hna y hy dy rfl).symm)
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hna] at hc
  omega

theorem base_complete {l : ℕ} {S : Finset V} (hr : Robust G l S)
    (hs : S.card = l+1) : G.IsClique (S : Set V) := by
  intro a ha b hb hab
  have sub : S.filter (G.Adj a) ⊆ S.erase a := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨h₂.ne.symm, h₁⟩
  have he := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem ha, hs, Nat.add_sub_cancel]
    exact degree_lower G hr (by omega) ha)
  exact (mem_filter.mp (he.symm ▸ (mem_erase.mpr ⟨hab.symm,hb⟩ : b ∈ S.erase a) :
    b ∈ S.filter (G.Adj a))).2

theorem degree_upper {l : ℕ} {S : Finset V} {a : V} (hf : G.CliqueFree (l+3))
    (hc : G.IsClique (↑(S.filter (G.Adj a)) : Set V)) :
    (S.filter (G.Adj a)).card ≤ l+1 := by
  let N := S.filter (G.Adj a)
  have ha : a ∉ N := by simp [N]
  have hcl : G.IsClique (↑(insert a N) : Set V) := by
    rw [coe_insert]
    exact hc.insert fun _ hx _ => (mem_filter.mp hx).2
  by_contra! he
  have hn : l+1 < N.card := he
  have hsize : l+3 ≤ (insert a N).card := by
    rw [card_insert_of_notMem ha]
    omega
  exact (SimpleGraph.CliqueFree.mono hsize hf) _ ⟨hcl,rfl⟩

end ChordalClique
