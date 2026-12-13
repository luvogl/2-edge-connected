module

public import Solution.Banks.ChainWitnessEncoding
import all Solution.Banks.ChainWitnessEncoding
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.PathCoordinateEncoding
import all Solution.Banks.PathOrientationEncoding
import all Solution.Banks.BankWeights
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Exchanges.ScanCuts
import Solution.Graph.DegreeEncoding
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Mark the banks to double in each residual-chain purchase. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def ChainPurchaseInput.planWord (c : ChainPurchaseInput) : Word :=
  centerStateWord ⟨c,c.centerVertices⟩

private abbrev PlanEdge := (c : ChainPurchaseInput) × E c.p.Q

private def planEdgeWord (e : PlanEdge) : Word :=
  frameWord (List.replicate e.2.val true) e.1.planWord

private def planPathEdge (e : PlanEdge) : PathEdge := ⟨e.1.pathData,e.2⟩

private def planEdgeRanks : WordQuery planEdgeWord (fun e => rankedEdgeWord (planPathEdge e)) :=
  let raw := WordQuery.id planEdgeWord
  raw.left.pair raw.right.left.left.right.left

private def planEdgeBase : WordQuery planEdgeWord (fun e => pathEdgeWord (planPathEdge e)) :=
  let raw := WordQuery.id planEdgeWord
  raw.left.pair raw.right.left.left.right.left.left

private def planEnds : WordQuery planEdgeWord (fun e => frameWord (List.replicate (e.1.p.Q.ends e.2).1.val true)
    (List.replicate (e.1.p.Q.ends e.2).2.val true)) :=
  planEdgeBase.pipe (pathEndpoints.reindex planPathEdge)

private def inChainBanks : WordQuery planEdgeWord (fun e => [decide (e.2 ∈ e.1.banks)]) :=
  let raw := WordQuery.id planEdgeWord
  raw.left.maskBit raw.right.left.left.right.left.left.right

private def endBankBit : WordQuery planEdgeWord
    (fun e => [decide (e.1.p.Q.degree e.1.banks (e.1.p.Q.ends e.2).1 ≤ 1 ∨
      e.1.p.Q.degree e.1.banks (e.1.p.Q.ends e.2).2 ≤ 1)]) :=
  let data := (WordQuery.id planEdgeWord).right.left.left.right.left.left
  let lo := (planEnds.left.pair data).mapOutput Machine.degreeAtMostOne
    (fun e => Machine.runs_degreeAtMostOne e.1.p.Q e.1.banks (e.1.p.Q.ends e.2).1)
  let hi := (planEnds.right.pair data).mapOutput Machine.degreeAtMostOne
    (fun e => Machine.runs_degreeAtMostOne e.1.p.Q e.1.banks (e.1.p.Q.ends e.2).2)
  (lo.orBit hi).castOutput (fun e => by rw [← Bool.decide_or])

private abbrev PlanCenter := (e : PlanEdge) × V e.1.p.Q

private def planCenterWord (a : PlanCenter) : Word :=
  frameWord (List.replicate a.2.val true) (planEdgeWord a.1)

private def centerCoversBank : WordQuery planCenterWord (fun a =>
    [decide (a.2 ∈ a.1.1.centerVertices ∧ a.1.1.position a.1.2 ∈ tripleBoundary (a.1.1.rank a.2))]) :=
  let raw := WordQuery.id planCenterWord
  let u := (raw.left.pair raw.right.right.left.left).pipe (rankedCenterTicks.reindex fun a : PlanCenter => ⟨a.1.1,a.2⟩)
  let v := raw.right.pipe ((planEdgeRanks.pipe (highRankTicks.reindex planPathEdge)).reindex Sigma.fst)
  let plus := addTicks u 1
  let h := (v.natValue.eqNat u.natValue).orBit (v.natValue.eqNat plus.natValue)
  ((raw.left.maskBit raw.right.right.right).andBit h).castOutput fun a => by
    congr 1
    rw [← Bool.decide_or,← Bool.decide_and]
    apply decide_eq_decide.mpr
    change (a.2 ∈ a.1.1.centerVertices ∧ (a.1.1.position a.1.2 = a.1.1.rank a.2 ∨
      a.1.1.position a.1.2 = a.1.1.rank a.2 + 1)) ↔ _
    simp only [tripleBoundary,mem_insert,mem_singleton]

private def savedBankBit : WordQuery planEdgeWord (fun e =>
    [decide (e.1.position e.2 ∈ e.1.centers.biUnion tripleBoundary)]) :=
  let raw := WordQuery.id planEdgeWord
  let n := raw.right.left.left.pipe (chainVertexWidth.reindex Sigma.fst)
  ((n.pair raw).checkExists (n := fun a => a.1.p.Q.n) (dataWord := planEdgeWord)
    (p := fun a (v : V a.1.p.Q) => v ∈ a.1.centerVertices ∧ a.1.position a.2 ∈ tripleBoundary (a.1.rank v))
    centerCoversBank).castOutput fun a => by
      congr 1
      apply decide_eq_decide.mpr
      rw [← a.1.centerVertices_image]
      simp only [mem_biUnion,mem_image]
      exact ⟨fun ⟨v,hv,hh⟩ => ⟨_,⟨v,hv,rfl⟩,hh⟩,fun ⟨_,⟨v,hv,rfl⟩,hh⟩ => ⟨v,hv,hh⟩⟩

private def prevFirstDouble : WordQuery planEdgeWord (fun e => [decide (e.2 ∈ e.1.firstDoubles)]) :=
  (inChainBanks.andBit (savedBankBit.notBit.orBit endBankBit)).castOutput fun e => by
    congr 1
    rw [← decide_not,← Bool.decide_or,← Bool.decide_and]
    apply decide_eq_decide.mpr
    simp only [ChainPurchaseInput.firstDoubles,ChainPurchaseInput.savedBanks,ChainPurchaseInput.endBanks,
      mem_union,mem_sdiff,mem_filter]
    tauto

private abbrev SpanEdge := (e : PlanEdge) × E e.1.p.Q

private def spanEdgeWord (a : SpanEdge) : Word :=
  frameWord (List.replicate a.2.val true) (planEdgeWord a.1)

private def otherLabelRanks (a : SpanEdge) : PathEdge := ⟨a.1.1.pathData,a.2⟩

private def spanTestBit : WordQuery spanEdgeWord (fun a =>
    [decide (a.2 ∈ a.1.1.intrachain ∧ a.1.1.lo a.2+1 < a.1.1.hi a.2 ∧
      a.1.1.lo a.2 < a.1.1.position a.1.2 ∧ a.1.1.position a.1.2 ≤ a.1.1.hi a.2)]) :=
  let raw := WordQuery.id spanEdgeWord
  let bounds := raw.left.pair raw.right.right.left.left.right.left
  let lo := bounds.pipe (lowRankTicks.reindex otherLabelRanks)
  let hi := bounds.pipe (highRankTicks.reindex otherLabelRanks)
  let pos := raw.right.pipe ((planEdgeRanks.pipe (highRankTicks.reindex planPathEdge)).reindex Sigma.fst)
  let chosen := raw.left.maskBit raw.right.right.left.left.right.right
  let long := (addTicks lo 1).natValue.compareNat hi.natValue
  let below := lo.natValue.compareNat pos.natValue
  let above := (hi.natValue.compareNat pos.natValue).notBit
  (chosen.andBit (long.andBit (below.andBit above))).castOutput fun a => by
    congr 1
    rw [← decide_not,← Bool.decide_and,← Bool.decide_and,← Bool.decide_and]
    simp only [not_lt]
    rfl

private def spanDoubleBit : WordQuery planEdgeWord (fun a =>
    [decide (a.1.position a.2 ∈ spannedBanks a.1.lo a.1.hi a.1.intrachain)]) :=
  let raw := WordQuery.id planEdgeWord
  let width := raw.right.left.left.left.left.pipe (dataLabelTicks.reindex fun a : PlanEdge => a.1.p.data)
  ((width.pair raw).checkExists (n := fun a => a.1.p.Q.m) (dataWord := planEdgeWord)
    (p := fun a (e : E a.1.p.Q) =>
      e ∈ a.1.intrachain ∧ a.1.lo e+1 < a.1.hi e ∧ a.1.lo e < a.1.position a.2 ∧ a.1.position a.2 ≤ a.1.hi e)
    spanTestBit).castOutput fun a => by
      congr 1
      apply decide_eq_decide.mpr
      simp only [spannedBanks,mem_biUnion,mem_filter,mem_Ioc]
      exact exists_congr (fun _ => and_assoc.symm)

private def planPhysicalEdge (a : PlanEdge) : EdgeIndex := ⟨a.1.p.data,a.2⟩

private def planPhysicalArgs : WordQuery planEdgeWord (fun a => edgeWord (planPhysicalEdge a)) :=
  let raw := WordQuery.id planEdgeWord
  raw.left.pair raw.right.left.left.left.left

private def sideSlackBit (side : Bool) : WordQuery planEdgeWord
    (fun a => [decide ((a.1.p.data.input.ratio : ℝ) <
      a.1.p.G.childSlack a.1.p.x (a.1.p.G.bankEndpoint a.1.p.F a.2 side))]) :=
  let original := planPhysicalArgs.pipe ((endpointBlock side).reindex planPhysicalEdge)
  let parsed := (WordQuery.id planEdgeWord).right.left.left.left.left.left
  let all := (parsed.pipe (labels.reindex fun a : PlanEdge => a.1.p.data.input)).castOutput
    (right := fun a => setWord (univ : Edges a.1.p.G)) (fun a => by simp [setWord,List.ofFn_const])
  let cut : WordQuery planEdgeWord (fun a => setWord (a.1.p.G.cut univ (a.1.p.G.bankEndpoint a.1.p.F a.2 side))) :=
    (parsed.left.pair (original.pair all)).mapOutput Machine.scanCutMask fun a => by
      change Machine.scanCutMask.runs (scanCutWord a.1.p.G (a.1.p.G.bankEndpoint a.1.p.F a.2 side) univ) _
      exact Machine.runs_scanCutMask a.1.p.G (a.1.p.G.bankEndpoint a.1.p.F a.2 side) univ
  let w := cut.sumOn parsed.right.left
  let r := parsed.right.right.left
  let two := WordQuery.const planEdgeWord (ratWord 2)
  ((two.addRat (two.mulRat r)).lessRat w).castOutput fun a => by
    congr 1
    apply decide_eq_decide.mpr
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    unfold childSlack mass
    change 2 + 2 * (a.1.p.data.input.ratio : ℝ) <
      ∑ e ∈ a.1.p.G.cut univ (a.1.p.G.bankEndpoint a.1.p.F a.2 side), a.1.p.x e ↔ _
    constructor <;> intro h <;> linarith

private def highDoubleBit : WordQuery planEdgeWord (fun a => [decide (a.2 ∈ a.1.highBanks)]) :=
  (inChainBanks.choose ((sideSlackBit false).orBit (sideSlackBit true)) (WordQuery.const planEdgeWord [false])).castOutput
    (right := fun a => [decide (a.2 ∈ a.1.highBanks)]) fun a => by
      by_cases he : a.2 ∈ a.1.banks
      · have hh := a.1.p.candidate_ends (a.1.p.data.leader_candidate (a.1.banks_leaders he))
        have h₀ := (a.1.p.G.component_eq_iff _ _ _).mpr (a.1.p.G.joined_componentRoot a.1.p.F (a.1.p.G.ends a.2).1)
        have h₁ := (a.1.p.G.component_eq_iff _ _ _).mpr (a.1.p.G.joined_componentRoot a.1.p.F (a.1.p.G.ends a.2).2)
        simp only [he,decide_true,ite_true,← Bool.decide_or,ChainPurchaseInput.highBanks,mem_filter,true_and]
        congr 1
        apply decide_eq_decide.mpr
        unfold Problem.slack
        rw [ite_eq_left hh.1,ite_eq_left hh.2]
        change _ ↔ (a.1.p.data.input.ratio : ℝ) <
          a.1.p.G.childSlack a.1.p.x (a.1.p.G.component a.1.p.F (a.1.p.G.componentRoot a.1.p.F (a.1.p.G.ends a.2).1)) ∨ _
        rw [← h₀,← h₁]
        simp [bankEndpoint,Graph.arcEnds]
      · simp [he,ChainPurchaseInput.highBanks]

private def prevSecondDouble : WordQuery planEdgeWord (fun e => [decide (e.2 ∈ e.1.secondDoubles)]) :=
  ((inChainBanks.andBit (spanDoubleBit.orBit endBankBit)).orBit highDoubleBit).castOutput fun a => by
    congr 1
    rw [← Bool.decide_or,← Bool.decide_and,← Bool.decide_or]
    apply decide_eq_decide.mpr
    simp only [ChainPurchaseInput.secondDoubles,ChainPurchaseInput.spanDoubles,ChainPurchaseInput.endBanks,mem_union,mem_filter]
    tauto

private def planLabelWidth : WordQuery ChainPurchaseInput.planWord (fun a => List.replicate a.p.Q.m true) :=
  (WordQuery.id ChainPurchaseInput.planWord).left.left.left.left.pipe (dataLabelTicks.reindex fun a : ChainPurchaseInput => a.p.data)

private def firstDoublesQuery : WordQuery ChainPurchaseInput.planWord (fun a => setWord a.firstDoubles) :=
  (planLabelWidth.pair (WordQuery.id ChainPurchaseInput.planWord)).writeMask
    (n := fun a => a.p.Q.m) (dataWord := ChainPurchaseInput.planWord)
    (p := fun a (e : E a.p.Q) => e ∈ a.firstDoubles) prevFirstDouble |>.castOutput (fun a => by congr 1; ext e; simp)

private def secondDoublesQuery : WordQuery ChainPurchaseInput.planWord (fun a => setWord a.secondDoubles) :=
  (planLabelWidth.pair (WordQuery.id ChainPurchaseInput.planWord)).writeMask
    (n := fun a => a.p.Q.m) (dataWord := ChainPurchaseInput.planWord)
    (p := fun a (e : E a.p.Q) => e ∈ a.secondDoubles) prevSecondDouble |>.castOutput (fun a => by congr 1; ext e; simp)

end WeightedECSS.Bank
