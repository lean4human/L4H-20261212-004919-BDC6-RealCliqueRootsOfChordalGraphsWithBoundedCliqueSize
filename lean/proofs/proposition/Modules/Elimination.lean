import CliqueSum
import RealRoots

namespace ChordalClique
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

inductive Order (l : ℕ) : Finset V → Prop where
  | base (S : Finset V) (size : S.card = l+1) (complete : G.IsClique (S : Set V)) :
      Order l S
  | step (S : Finset V) (a : V) (ha : a ∉ S)
      (hc : G.IsClique (↑(S.filter (G.Adj a)) : Set V))
      (degree : (S.filter (G.Adj a)).card = l ∨ (S.filter (G.Adj a)).card = l+1)
      (rest : Order l S) : Order l (insert a S)

theorem factor {l : ℕ} {S : Finset V} (h : Order G l S) :
    ∃ m b : ℕ, b < m ∧ ∀ z : ℂ,
      value G S z = (1+z)^l * (1+(m : ℂ)*z+(b : ℂ)*z^2) := by
  induction h with
  | base S hs hc =>
    refine ⟨1, 0, by decide, fun z => ?_⟩
    rw [complete_value G S z hc, hs, pow_succ]
    simp
  | step S a ha hc hd _ ih =>
    obtain ⟨m,b,hb,H⟩ := ih
    rcases hd with hd | hd
    · refine ⟨m+1,b,by omega,fun z => ?_⟩
      rw [insert_value G S a ha z hc, H, hd]
      push_cast
      ring
    · refine ⟨m+1,b+1,by omega,fun z => ?_⟩
      rw [insert_value G S a ha z hc, H, hd, pow_succ]
      push_cast
      ring

theorem real_of_order [Fintype V] {l : ℕ} (h : Order G l univ) (z : ℂ)
    (hz : (∑ k ∈ range (Fintype.card V + 1), ((G.cliqueFinset k).card : ℂ) * z^k) = 0) :
    z.im = 0 := by
  obtain ⟨m,b,hb,H⟩ := factor G h
  rw [← value_univ, H] at hz
  exact factored_real l m b hb z hz

end ChordalClique
