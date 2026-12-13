import Sides
import BuildOrder

namespace ChordalClique
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem outside (hc : Chordal G) (S : Finset V) (K : Finset V)
    (hk : G.IsClique (K : Set V)) (hs : ∃ x ∈ S, x ∉ K) :
    ∃ a ∈ S, a ∉ K ∧ G.IsClique (↑(S.filter (G.Adj a)) : Set V) := by
  classical
  induction S using Finset.strongInductionOn generalizing K with
  | _ S ih =>
    by_cases h : G.IsClique (S : Set V)
    · obtain ⟨a,ha,na⟩ := hs
      exact ⟨a,ha,na,h.subset (show (↑(S.filter (G.Adj a)) : Set V) ⊆ S from filter_subset _ _)⟩
    obtain ⟨L,R,p,m,out⟩ := choose_sides h hk
    let D := S.filter fun x => x ∉ L ∧ Touch G L x
    have d (x) (hx : x ∈ D) : x ∈ S ∧ x ∉ L ∧ Touch G L x := mem_filter.mp hx
    have hd := p.boundary_clique m hc D d
    have sub : L ∪ D ⊆ S := union_subset p.left (filter_subset _ _)
    have strict : L ∪ D ⊂ S := by
      obtain ⟨y,hy⟩ := p.rn
      refine ⟨sub,fun back => ?_⟩
      rcases mem_union.mp (back (p.right hy)) with hL | hD
      · exact (p.sep y hL y hy).1 rfl
      obtain ⟨x,hx,he⟩ := (d y hD).2.2
      exact (p.sep x hx y hy).2 he.symm
    obtain ⟨w,hw⟩ := p.ln
    obtain ⟨a,ha,na,ca⟩ := ih (L ∪ D) strict D hd
      ⟨w,mem_union_left _ hw, fun hD => (d w hD).2.1 hw⟩
    have al := (mem_union.mp ha).resolve_right na
    refine ⟨a,sub ha,out a al,ca.subset ?_⟩
    intro x hx
    obtain ⟨sx,ax⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨?_,ax⟩
    by_cases xl : x ∈ L
    · exact mem_union_left _ xl
    exact mem_union_right _ (mem_filter.mpr ⟨sx,xl,⟨a,al,ax.symm⟩⟩)

theorem has_vertex (hc : Chordal G) : HasVertex G := by
  intro S hs
  obtain ⟨w,hw⟩ := hs
  obtain ⟨a,ha,_,ca⟩ := outside G hc S ∅ (by simp) ⟨w,hw,notMem_empty _⟩
  exact ⟨a,ha,ca⟩

end ChordalClique
