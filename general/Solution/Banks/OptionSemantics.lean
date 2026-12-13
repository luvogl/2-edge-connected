module

public import Solution.Banks.OptionEncoding
public import Solution.Banks.ChainOrientation
public import Solution.Banks.SimpleMasks
import all Solution.Banks.OptionEncoding
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Paths.PieceStructure
import Mathlib.Tactic

/-! Relabel a quotient adjacency by either physical option without changing its endpoints. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private theorem Data.leader_option (a : Data) {e : E a.input.G} (he : e ∈ a.leaders) : e ∈ a.options :=
  (mem_filter.mp he).1

private theorem Data.leader_candidate (a : Data) {e : E a.input.G} (he : e ∈ a.leaders) : e ∈ a.input.X :=
  (Data.options_mem.mp (a.leader_option he)).1

private theorem Data.same_bank_quotient_ends (a : Data) {e f : E a.input.G}
    (he : e ∈ a.input.X) (hf : f ∈ a.input.X)
    (h : a.input.G.sameLocalBank a.input.F e f) :
    a.quotient.unorderedEnds e = a.quotient.unorderedEnds f := by
  let G := a.input.G
  let F := a.input.F
  let Q := a.quotient
  apply (Q.simpleMask_ends_iff e (Q.ends f).1 (Q.ends f).2).mpr
  rcases (G.sameLocalBank_iff_endpoints (a.between e he) (a.between f hf)).mp h with h | h
  · exact Or.inl ⟨(G.componentRoot_eq_iff _ _ _).mpr ((G.component_eq_iff _ _ _).mp h.1),
      (G.componentRoot_eq_iff _ _ _).mpr ((G.component_eq_iff _ _ _).mp h.2)⟩
  · exact Or.inr ⟨(G.componentRoot_eq_iff _ _ _).mpr ((G.component_eq_iff _ _ _).mp h.1),
      (G.componentRoot_eq_iff _ _ _).mpr ((G.component_eq_iff _ _ _).mp h.2)⟩

private theorem Data.same_oriented_bank_of_quotient_ends (a : Data) {e f : E a.input.G}
    (h : a.quotient.unorderedEnds e = a.quotient.unorderedEnds f) :
    a.input.G.sameLocalBank a.input.F e f := by
  let G := a.input.G
  let F := a.input.F
  let Q := a.quotient
  apply G.sameLocalBank_of_end_connections
  rcases (Q.simpleMask_ends_iff _ _ _).mp h with h | h
  · exact Or.inl ⟨(G.componentRoot_eq_iff _ _ _).mp h.1,(G.componentRoot_eq_iff _ _ _).mp h.2⟩
  · exact Or.inr ⟨(G.componentRoot_eq_iff _ _ _).mp h.1,(G.componentRoot_eq_iff _ _ _).mp h.2⟩

private theorem Data.quotient_leaders_injective (a : Data) :
    Set.InjOn a.quotient.unorderedEnds (a.leaders : Set (E a.input.G)) :=
  fun _ he _ hf h => leader_bank_unique a he hf (a.same_oriented_bank_of_quotient_ends h)

private theorem Data.quotient_candidate_loopless (a : Data) {e : E a.input.G} (he : e ∈ a.input.X) :
    (a.quotient.ends e).1 ≠ (a.quotient.ends e).2 :=
  fun h => a.between e he ((a.input.G.componentRoot_eq_iff _ _ _).mp h)

private def physicalOption (p : OptionIndex) (flip : Bool) : E p.1.1.input.G :=
  if flip then p.1.1.mate p.1.2 p.property else p.1.2

private theorem physical_option_mem (p : OptionIndex) (flip : Bool) :
    physicalOption p flip ∈ p.1.1.input.X := by
  cases flip
  · exact (Data.options_mem.mp p.property).1
  · exact (p.1.1.mate_ok p.1.2 p.property).2.1

private theorem physical_option_bank (p : OptionIndex) (flip : Bool) :
    p.1.1.input.G.sameLocalBank p.1.1.input.F p.1.2 (physicalOption p flip) := by
  cases flip
  · exact fun _ _ => Iff.rfl
  · exact (p.1.1.mate_ok p.1.2 p.property).2.2.2.1

private theorem physical_option_quotient (p : OptionIndex) (flip : Bool) :
    p.1.1.quotient.unorderedEnds (physicalOption p flip) = p.1.1.quotient.unorderedEnds p.1.2 :=
  (p.1.1.same_bank_quotient_ends (Data.options_mem.mp p.property).1 (physical_option_mem p flip) (physical_option_bank p flip)).symm

private theorem physical_option_local_terminals (p : OptionIndex) (flip : Bool)
    {D : Shore p.1.1.input.G} (hD : D ∈ p.1.1.input.G.components p.1.1.input.F)
    (he : p.1.2 ∈ p.1.1.input.G.cut univ D) :
    p.1.1.input.G.degree p.1.1.input.F (p.1.1.input.G.insideBankEnd D (physicalOption p flip)) ≤ 1 := by
  have hh := p.1.1.input.G.opposite_choice_positions hD he (p.1.1.mate_ok p.1.2 p.property).2.2
  cases flip
  · exact hh.1
  · exact hh.2.1

private def positionSign (G : Graph) (F : Edges G) (D : Shore G) (u : V G) : Bool :=
  decide (∀ v ∈ G.bankTerminalMask F D, u ≤ v)

private theorem position_sign_eq_quotient (a : Data) {e : E a.input.G} {v : V a.input.G}
    (he : e ∈ a.input.G.cut univ (a.input.G.component a.input.F v)) :
    sideSign ⟨a,e⟩ (a.quotient.connectorSideAt e (a.input.G.componentRoot a.input.F v)) =
      positionSign a.input.G a.input.F (a.input.G.component a.input.F v)
        (a.input.G.insideBankEnd (a.input.G.component a.input.F v) e) := by
  let G := a.input.G
  let F := a.input.F
  let D := G.component F v
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hSide : ((a.quotient.ends e).2 = G.componentRoot F v) ↔ (G.ends e).2 ∈ D := by
    change G.componentRoot F (G.ends e).2 = G.componentRoot F v ↔ _
    rw [G.componentRoot_eq_iff,G.mem_component_iff]
    exact ⟨G.joined_symm,G.joined_symm⟩
  have hCross := ((G.mem_cut_iff _ _ _).mp he).2
  have hDec : a.quotient.connectorSideAt e (G.componentRoot F v) = decide ((G.ends e).2 ∈ D) :=
    decide_eq_decide.mpr hSide
  change sideSign ⟨a,e⟩ _ = positionSign G F D (G.insideBankEnd D e)
  rw [hDec]
  by_cases hv : (G.ends e).2 ∈ D
  · have hu : (G.ends e).1 ∉ D := fun h => hCross (iff_of_true h hv)
    have hD' : G.bankEndpoint F e true = D := G.component_eq_of_mem hD hv
    simp only [decide_eq_true hv,sideSign,terminalMaskAt,insideBankEnd,ite_eq_right hu,Graph.arcEnds,ite_true,Prod.fst_swap]
    change decide (∀ w ∈ G.bankTerminalMask F (G.bankEndpoint F e true), (G.ends e).2 ≤ w) = _
    rw [hD',positionSign]
  · have hu : (G.ends e).1 ∈ D := by
      by_contra hn
      exact hCross (iff_of_false hn hv)
    have hD' : G.bankEndpoint F e false = D := G.component_eq_of_mem hD hu
    simp only [decide_eq_false hv,sideSign,terminalMaskAt,insideBankEnd,ite_eq_left hu,Graph.arcEnds,Bool.false_eq_true,ite_false]
    change decide (∀ w ∈ G.bankTerminalMask F (G.bankEndpoint F e false), (G.ends e).1 ≤ w) = _
    rw [hD',positionSign]

private theorem physical_option_sign (p : OptionIndex) (flip : Bool) {v : V p.1.1.input.G}
    (hDCard : 1 < (p.1.1.input.G.component p.1.1.input.F v).card)
    (hDPath : p.1.1.input.G.paths (p.1.1.input.G.internal p.1.1.input.F (p.1.1.input.G.component p.1.1.input.F v)))
    (he : p.1.2 ∈ p.1.1.input.G.cut univ (p.1.1.input.G.component p.1.1.input.F v)) :
    positionSign p.1.1.input.G p.1.1.input.F (p.1.1.input.G.component p.1.1.input.F v)
      (p.1.1.input.G.insideBankEnd (p.1.1.input.G.component p.1.1.input.F v) (physicalOption p flip)) =
      (sideSign p.val (p.1.1.quotient.connectorSideAt p.1.2 (p.1.1.input.G.componentRoot p.1.1.input.F v)) ^^ flip) := by
  let G := p.1.1.input.G
  let F := p.1.1.input.F
  let D := G.component F v
  let e := p.1.2
  let f := p.1.1.mate e p.property
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hOpp := (p.1.1.mate_ok e p.property).2.2
  have hSign := position_sign_eq_quotient p.1.1 he
  change positionSign G F D _ = (sideSign ⟨p.1.1,e⟩ _ ^^ flip)
  rw [hSign]
  cases flip
  · simp only [physicalOption,Bool.false_eq_true,ite_false,Bool.xor_false]
    rfl
  · simp only [physicalOption,ite_true,Bool.xor_true]
    change positionSign G F D (G.insideBankEnd D f) = !positionSign G F D (G.insideBankEnd D e)
    have hPair := G.opposite_terminal_pair hD hDPath hDCard he hOpp
    have hNe := (G.opposite_choice_positions hD he hOpp).2.2 hDCard
    simp only [positionSign,hPair,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,← decide_not]
    change decide (G.insideBankEnd D f ≤ G.insideBankEnd D e ∧ G.insideBankEnd D f ≤ G.insideBankEnd D f) =
      decide (¬ (G.insideBankEnd D e ≤ G.insideBankEnd D e ∧ G.insideBankEnd D e ≤ G.insideBankEnd D f))
    simp only [le_rfl,and_true,true_and]
    exact decide_eq_decide.mpr ⟨fun h => not_le_of_gt (lt_of_le_of_ne h hNe.symm),
      fun h => le_of_lt (lt_of_not_ge h)⟩

end WeightedECSS.Bank
