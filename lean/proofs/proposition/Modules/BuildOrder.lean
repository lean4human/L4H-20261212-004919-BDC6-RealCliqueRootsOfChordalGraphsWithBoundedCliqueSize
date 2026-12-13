import Degree

namespace ChordalClique
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def HasVertex : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ a ∈ S, G.IsClique (↑(S.filter (G.Adj a)) : Set V)

theorem build_order (hv : HasVertex G) {l : ℕ} (hf : G.CliqueFree (l+3)) (S : Finset V)
    (hr : Robust G l S) (hs : l < S.card) : Order G l S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hbase : S.card = l+1
    · exact Order.base S hbase (base_complete G hr hbase)
    obtain ⟨a,ha,hc⟩ := hv S (card_pos.mp (by omega))
    have hlo := degree_lower G hr hs ha
    have hhi := degree_upper G hf hc
    have he : (S.erase a).filter (G.Adj a) = S.filter (G.Adj a) := by
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
    have hc' : G.IsClique (↑((S.erase a).filter (G.Adj a)) : Set V) := by rw [he]; exact hc
    have hr' : Robust G l (S.erase a) := by
      apply robust_remove G (notMem_erase a S) _ hc'
      rwa [insert_erase ha]
    have hs' : l < (S.erase a).card := by rw [card_erase_of_mem ha]; omega
    have hd : ((S.erase a).filter (G.Adj a)).card = l ∨
        ((S.erase a).filter (G.Adj a)).card = l+1 := by rw [he]; omega
    have rest := ih (S.erase a) (erase_ssubset ha) hr' hs'
    simpa only [insert_erase ha] using Order.step (S.erase a) a (notMem_erase a S) hc' hd rest

end ChordalClique
