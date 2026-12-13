import ShortPath

namespace ChordalClique
open Finset SimpleGraph
variable {V : Type} (G : SimpleGraph V)

def Chordal : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ v : Fin n → V, Function.Injective v →
    (∀ i j : Fin n, G.Adj (v i) (v j) ↔
      (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) → False

theorem no_ring (hc : Chordal G) {n : ℕ} (hn : 4 ≤ n) (v : ℕ → V)
    (pairs : ∀ i j, i < j → j < n → v i ≠ v j ∧
      (G.Adj (v i) (v j) ↔ i+1 = j ∨ (i=0 ∧ j+1=n))) : False := by
  apply hc n hn (fun i => v i.val)
  · intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((pairs _ _ h j.isLt).1 e).elim
    · exact h
    · exact ((pairs _ _ h i.isLt).1 e.symm).elim
  have rule (i j : Fin n) (h : i.val < j.val) :
      G.Adj (v i.val) (v j.val) ↔
      (i.val+1)%n = j.val ∨ (j.val+1)%n = i.val := by
    rw [(pairs _ _ h j.isLt).2, Nat.mod_eq_of_lt (show i.val+1 < n by omega)]
    by_cases e : j.val+1 = n
    · rw [e, Nat.mod_self]
      omega
    rw [Nat.mod_eq_of_lt (show j.val+1 < n by omega)]
    omega
  intro i j
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact rule i j h
  · obtain rfl := Fin.ext h
    simp only [SimpleGraph.irrefl, false_iff, not_or]
    by_cases e : i.val+1 = n
    · rw [e,Nat.mod_self]
      omega
    rw [Nat.mod_eq_of_lt (show i.val+1 < n by omega)]
    omega
  · exact (G.adj_comm _ _).trans ((rule j i h).trans or_comm)

theorem two_paths (hc : Chordal G) {L R : Finset V}
    (sep : ∀ x ∈ L, ∀ y ∈ R, x ≠ y ∧ ¬ G.Adj x y)
    {a b : V} {m n : ℕ} {f g : ℕ → V}
    (p : Clean G L a b m f) (q : Clean G R a b n g) : False := by
  have hm := p.long
  have hn := q.long
  let v := fun i => if i ≤ m then f i else g (m+n-i)
  apply no_ring G (n := m+n) hc (by omega) v
  intro i j hij hj
  dsimp [v]
  by_cases e : j ≤ m
  · rw [ite_eq_left e, ite_eq_left (show i ≤ m by omega), p.adj i j hij e]
    exact ⟨p.ne i j hij e, by omega⟩
  rw [ite_eq_right e]
  by_cases ei : i ≤ m
  · rw [ite_eq_left ei]
    by_cases h0 : i = 0
    · rw [h0,p.start,← q.start,q.adj 0 _ (by omega) (by omega)]
      exact ⟨q.ne 0 _ (by omega) (by omega), by omega⟩
    by_cases he : i = m
    · rw [he,p.finish,← q.finish,G.adj_comm,q.adj _ n (by omega) le_rfl]
      exact ⟨(q.ne _ n (by omega) le_rfl).symm, by omega⟩
    obtain ⟨h1,h2⟩ := sep _ (p.inside i (by omega) (by omega))
      _ (q.inside (m+n-j) (by omega) (by omega))
    exact ⟨h1, iff_of_false h2 (by omega)⟩
  rw [ite_eq_right ei,G.adj_comm,q.adj (m+n-j) (m+n-i) (by omega) (by omega)]
  exact ⟨(q.ne (m+n-j) (m+n-i) (by omega) (by omega)).symm, by omega⟩

end ChordalClique
