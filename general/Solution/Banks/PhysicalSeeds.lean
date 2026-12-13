module

public import Solution.Banks.SimpleMasks
public import Solution.Banks.LongCycleSeeds
public import Solution.Paths.InducedQuotient
import Mathlib.Tactic

/-! Express a three-edge cycle witness using cut masks and induced reachability. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem simpleMask_adj_iff_cuts (A : Edges G) (a b : V G) :
    (G.simpleMask A).Adj a b ↔ a ≠ b ∧ (G.cut A {a} ∩ G.cut A {b}).Nonempty := by
  constructor
  · rintro ⟨hn,e,he,hEnds⟩
    refine ⟨hn,e,mem_inter.mpr ⟨?_,?_⟩⟩ <;>
      rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
      simp [G.mem_cut_iff,he,h0,h1,hn,hn.symm]
  · rintro ⟨hn,e,he⟩
    obtain ⟨hh,hj⟩ := mem_inter.mp he
    have hEnds (v : V G) (h : e ∈ G.cut A {v}) : (G.ends e).1 = v ∨ (G.ends e).2 = v := by
      have hh := (G.mem_cut_iff _ _ _).mp h |>.2
      simp only [mem_singleton] at hh
      tauto
    refine ⟨hn,e,(G.mem_cut_iff _ _ _).mp hh |>.1,(G.simpleMask_ends_iff _ _ _).mpr ?_⟩
    rcases hEnds a hh with hL | hR <;> rcases hEnds b hj with hL' | hR'
    · exact (hn (hL.symm.trans hL')).elim
    · exact Or.inl ⟨hL,hR'⟩
    · exact Or.inr ⟨hL',hR⟩
    · exact (hn (hR.symm.trans hR')).elim

private theorem induced_adjacency (A : Edges G) (S : Shore G) {u v : V G} :
    (G.simpleMask (G.induceEdges A S)).Adj u v ↔ (G.simpleMask A).Adj u v ∧ u ∈ S ∧ v ∈ S := by
  constructor
  · rintro ⟨hn,e,he,hEnds⟩
    obtain ⟨he,ha,hb⟩ := mem_filter.mp he
    refine ⟨⟨hn,e,he,hEnds⟩,?_⟩
    rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact ⟨h0 ▸ ha,h1 ▸ hb⟩
    · exact ⟨h1 ▸ hb,h0 ▸ ha⟩
  · rintro ⟨⟨hn,e,he,hEnds⟩,hu,hv⟩
    refine ⟨hn,e,mem_filter.mpr ⟨he,?_⟩,hEnds⟩
    rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact ⟨h0.symm ▸ hu,h1.symm ▸ hv⟩
    · exact ⟨h0.symm ▸ hv,h1.symm ▸ hu⟩

private theorem induced_support (A : Edges G) (S : Shore G) {u v : V G}
    (p : (G.simpleMask (G.induceEdges A S)).Walk u v) (hu : u ∈ S) :
    ∀ x ∈ p.support, x ∈ S := by
  induction p with
  | nil => simpa
  | cons h p ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact ih ((G.induced_adjacency A S).mp h).2.2 x hx

private def restrictWalk (A : Edges G) (S : Shore G) {u v : V G}
    (p : (G.simpleMask A).Walk u v) (hp : ∀ x ∈ p.support, x ∈ S) :
    (G.simpleMask (G.induceEdges A S)).Walk u v := by
  induction p with
  | nil => exact .nil
  | cons h p ih =>
    apply SimpleGraph.Walk.cons ((G.induced_adjacency A S).mpr
      ⟨h,hp _ (by simp),hp _ (List.mem_cons_of_mem _ p.start_mem_support)⟩)
    exact ih fun x hx => hp x (List.mem_cons_of_mem _ hx)

@[expose] def bankSeed (A : Edges G) (a b c d : V G) : Prop :=
  (G.simpleMask A).Adj a b ∧ (G.simpleMask A).Adj b c ∧ (G.simpleMask A).Adj c d ∧ a ≠ d ∧
  G.joined (G.induceEdges A ({b,c} : Shore G)ᶜ) d a

theorem bankSeed_iff (A : Edges G) (a b c d : V G) :
    G.bankSeed A a b c d ↔ Bank.LongSeed (G.simpleMask A) a b c d := by
  let S : Shore G := ({b,c} : Shore G)ᶜ
  let B := G.induceEdges A S
  constructor
  · rintro ⟨hab,hbc,hcd,had,hr⟩
    obtain ⟨q⟩ := (G.simpleMask_joined B d a).mpr hr
    let p := q.toPath
    have hd : d ∈ S := by
      have h := q.adj_snd (fun h => had h.eq.symm)
      exact ((G.induced_adjacency A S).mp h).2.1
    have hSup (v : V G) (hv : v ∈ p.val.support) : v ∈ S := G.induced_support A S p.val hd v hv
    let hSub : G.simpleMask B ≤ G.simpleMask A := fun _ _ h => ((G.induced_adjacency A S).mp h).1
    refine ⟨hab,hbc,hcd,had,p.val.mapLe hSub,p.property.mapLe _,?_⟩
    simp only [SimpleGraph.Walk.support_mapLe_eq_support]
    constructor
    · exact fun h => (mem_compl.mp (hSup b h)) (mem_insert_self _ _)
    · exact fun h => (mem_compl.mp (hSup c h)) (mem_insert_of_mem (mem_singleton_self _))
  · rintro ⟨hab,hbc,hcd,had,p,_,hb,hc⟩
    refine ⟨hab,hbc,hcd,had,(G.simpleMask_joined B d a).mp ⟨G.restrictWalk A S p ?_⟩⟩
    intro w hw
    apply mem_compl.mpr
    rintro hh
    rcases mem_insert.mp hh with rfl | hwc
    · exact hb hw
    · obtain rfl := mem_singleton.mp hwc
      exact hc hw

end WeightedECSS.Graph
