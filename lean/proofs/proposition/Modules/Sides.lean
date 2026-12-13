import NoHole

namespace ChordalClique
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

theorem linked_insert {S : Finset V} {a : V} (hl : Linked G S)
    (h : Touch G S a) : Linked G (insert a S) := by
  obtain ⟨w,hw,haw⟩ := h
  intro P step x hx y hy px
  have ha := mem_insert_self a S
  have inc : S ⊆ insert a S := subset_insert _ _
  have old := hl P (fun u hu v hv => step u (inc hu) v (inc hv))
  have pw : P w := by
    rcases mem_insert.mp hx with e | hx'
    · exact step a ha w (inc hw) haw (e ▸ px)
    exact old x hx' w hw px
  rcases mem_insert.mp hy with e | hy'
  · exact e.symm ▸ step w (inc hw) a ha haw.symm pw
  exact old w hw y hy' pw

structure Sides (S L R : Finset V) : Prop where
  left : L ⊆ S
  right : R ⊆ S
  ln : L.Nonempty
  rn : R.Nonempty
  ll : Linked G L
  rl : Linked G R
  sep : ∀ x ∈ L, ∀ y ∈ R, x ≠ y ∧ ¬ G.Adj x y

variable {G} {S L R : Finset V}

omit [DecidableEq V] in
theorem Sides.swap (p : Sides G S L R) : Sides G S R L :=
  ⟨p.right,p.left,p.rn,p.ln,p.rl,p.ll,fun x hx y hy =>
    ⟨(p.sep y hy x hx).1.symm,fun h => (p.sep y hy x hx).2 h.symm⟩⟩

def Largest (G : SimpleGraph V) (S L R : Finset V) : Prop :=
  ∀ A B, Sides G S A B → A.card + B.card ≤ L.card + R.card

theorem Sides.boundary (p : Sides G S L R) (h : Largest G S L R)
    {x : V} (hx : x ∈ S) (hn : x ∉ L) (ht : Touch G L x) : Touch G R x := by
  by_contra hh
  have he : Sides G S (insert x L) R := by
    refine ⟨insert_subset hx p.left,p.right,insert_nonempty _ _,p.rn,
      linked_insert G p.ll ht,p.rl,?_⟩
    intro u hu v hv
    rcases mem_insert.mp hu with e | h'
    · subst u
      refine ⟨?_,fun he => hh ⟨v,hv,he⟩⟩
      intro eq
      obtain ⟨w,hw,hw'⟩ := ht
      exact (p.sep w hw v hv).2 (eq ▸ hw'.symm)
    exact p.sep u h' v hv
  have := h _ _ he
  rw [card_insert_of_notMem hn] at this
  omega

theorem Sides.boundary_clique (p : Sides G S L R) (h : Largest G S L R)
    (hc : Chordal G) (D : Finset V)
    (hd : ∀ x ∈ D, x ∈ S ∧ x ∉ L ∧ Touch G L x) : G.IsClique (D : Set V) := by
  intro a ha b hb hab
  by_contra hn
  obtain ⟨sa,na,ta⟩ := hd a ha
  obtain ⟨sb,nb,tb⟩ := hd b hb
  obtain ⟨_,_,f⟩ := clean_exists G p.ll ta tb hab hn
  obtain ⟨_,_,g⟩ := clean_exists G p.rl (p.boundary h sa na ta) (p.boundary h sb nb tb) hab hn
  exact two_paths G hc p.sep f g

theorem choose_sides (hn : ¬ G.IsClique (S : Set V)) {K : Finset V}
    (hk : G.IsClique (K : Set V)) :
    ∃ L R, Sides G S L R ∧ Largest G S L R ∧ ∀ x ∈ L, x ∉ K := by
  classical
  let pairs := (S.powerset ×ˢ S.powerset).filter (fun p => Sides G S p.1 p.2)
  have mem (A B : Finset V) (p : Sides G S A B) : (A,B) ∈ pairs :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr p.left,mem_powerset.mpr p.right⟩,p⟩
  obtain ⟨u,v,ne,e⟩ := (G.not_isClique_iff).mp hn
  have sing (x : V) : Linked G {x} := by
    intro P _ i hi j hj pi
    rwa [mem_singleton.mp hj, ← mem_singleton.mp hi]
  have p0 : Sides G S {u.val} {v.val} := by
    refine ⟨singleton_subset_iff.mpr u.property, singleton_subset_iff.mpr v.property,
      singleton_nonempty _,singleton_nonempty _,sing _,sing _,?_⟩
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact ⟨fun he => ne (Subtype.ext he), e⟩
  obtain ⟨⟨A,B⟩,hp,hm⟩ := exists_max_image pairs (fun p => p.1.card + p.2.card)
    ⟨_,mem _ _ p0⟩
  have p : Sides G S A B := (mem_filter.mp hp).2
  have m : Largest G S A B := fun U W h => hm (U,W) (mem U W h)
  by_cases h : ∀ x ∈ A, x ∉ K
  · exact ⟨A,B,p,m,h⟩
  push Not at h
  obtain ⟨x,hx,hk'⟩ := h
  refine ⟨B,A,p.swap,?_,?_⟩
  · intro U W hu
    rw [Nat.add_comm B.card]
    exact m U W hu
  intro y hy hy'
  exact (p.sep _ hx _ hy).2 (hk hk' hy' (p.sep _ hx _ hy).1)

end ChordalClique
