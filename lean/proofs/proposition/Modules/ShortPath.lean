import Mathlib

namespace ChordalClique
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V)

structure Route (S : Finset V) (a b : V) (n : ℕ) (f : ℕ → V) : Prop where
  start : f 0 = a
  finish : f n = b
  inside : ∀ i, 0 < i → i < n → f i ∈ S
  edge : ∀ i, i < n → G.Adj (f i) (f (i+1))

def Linked (S : Finset V) : Prop :=
  ∀ P : V → Prop, (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → P x → P y) →
    ∀ x ∈ S, ∀ y ∈ S, P x → P y

def Touch (S : Finset V) (a : V) : Prop := ∃ x ∈ S, G.Adj a x

theorem extend {S : Finset V} {a x y : V} {n : ℕ} {f : ℕ → V}
    (r : Route G S a x n f) (hx : x ∈ S) (h : G.Adj x y) :
    ∃ m g, Route G S a y m g := by
  refine ⟨n+1, fun i => if i ≤ n then f i else y, ?_⟩
  constructor
  · simpa using r.start
  · simp
  · intro i hi hin
    rw [ite_eq_left (show i ≤ n by omega)]
    by_cases e : i = n
    · rwa [e, r.finish]
    exact r.inside i hi (by omega)
  · intro i hi
    by_cases e : i = n
    · simpa [e, r.finish] using h
    simpa [show i ≤ n by omega, show i+1 ≤ n by omega] using r.edge i (by omega)

theorem route_exists {S : Finset V} (hl : Linked G S) {a b : V}
    (ha : Touch G S a) (hb : Touch G S b) : ∃ n f, Route G S a b n f := by
  obtain ⟨x,hx,hax⟩ := ha
  obtain ⟨y,hy,hby⟩ := hb
  let P := fun z => ∃ n f, Route G S a z n f
  have px : P x := by
    refine ⟨1, fun i => if i = 0 then a else x, rfl,rfl,?_,?_⟩
    · omega
    · intro i hi
      simpa [show i = 0 by omega] using hax
  have step : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P u → P v := by
    rintro u hu v _ huv ⟨n,f,r⟩
    exact extend G r hu huv
  obtain ⟨n,f,r⟩ := hl P step x hx y hy px
  exact extend G r hy hby.symm

structure Clean (S : Finset V) (a b : V) (n : ℕ) (f : ℕ → V) extends Route G S a b n f where
  long : 2 ≤ n
  adj : ∀ i j, i < j → j ≤ n → (G.Adj (f i) (f j) ↔ i+1 = j)
  ne : ∀ i j, i < j → j ≤ n → f i ≠ f j

theorem clean_exists {S : Finset V} (hl : Linked G S) {a b : V}
    (ha : Touch G S a) (hb : Touch G S b) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    ∃ n f, Clean G S a b n f := by
  classical
  have ex := route_exists G hl ha hb
  let n := Nat.find ex
  obtain ⟨f,r⟩ : ∃ f, Route G S a b n f := Nat.find_spec ex
  have long : 2 ≤ n := by
    by_contra! h
    interval_cases n
    · exact hab (r.start.symm.trans r.finish)
    · exact hn (by simpa [r.start,r.finish] using r.edge 0 (by decide))
  have adj : ∀ i j, i < j → j ≤ n → (G.Adj (f i) (f j) ↔ i+1 = j) := by
    intro i j hij hj
    refine ⟨fun e => ?_, fun eq => eq ▸ r.edge i (by omega)⟩
    by_contra neq
    let d := j - i - 1
    let g := fun k => if k ≤ i then f k else f (k+d)
    have shorter : Route G S a b (n-d) g := by
      constructor
      · simpa [g] using r.start
      · have hi : ¬ n-d ≤ i := by omega
        simpa [g,hi, Nat.sub_add_cancel (show d ≤ n by omega)] using r.finish
      · intro k hk hk'
        dsimp [g]
        split
        · exact r.inside k hk (by omega)
        · exact r.inside _ (by omega) (by omega)
      · intro k hk
        dsimp [g]
        split
        · split
          · exact r.edge k (by omega)
          · rw [show k = i by omega, show i+1+d = j by omega]
            exact e
        · rw [ite_eq_right (show ¬ k+1 ≤ i by omega), show k+1+d = k+d+1 by omega]
          exact r.edge _ (by omega)
    have hm : n ≤ n-d := Nat.find_min' ex ⟨g,shorter⟩
    omega
  refine ⟨n,f,r,long,adj,?_⟩
  intro i j hij hj eq
  by_cases hi : i = 0
  · by_cases hj' : j = n
    · exact hab (by simpa [hi,hj',r.start,r.finish] using eq)
    have e := r.edge j (by omega)
    rw [← eq] at e
    have := (adj i (j+1) (by omega) (by omega)).mp e
    omega
  have e := r.edge (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i), eq] at e
  have := (adj (i-1) j (by omega) hj).mp e
  omega

end ChordalClique
