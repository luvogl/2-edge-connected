module

public import Solution.Frontier.RouteRows
public import Solution.Frontier.GuessCoverage
public import Solution.Frontier.FrontierRouteBudget
import Solution.Optimization.RationalQueries
import Solution.Optimization.RationalArithmetic
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.CountedWords
import Solution.Machines.MaskSlices
import Mathlib.Tactic

/-! Decode a guess's cheapest route, including the physical frontier,
the distinct bypass labels, and the charge for comparing it across guesses. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

@[reducible, expose] def routeAnswer : SegmentRoutes.Answer := ⟨x.frontierRoutes.routes,x.frontierRoutes.routes.answer⟩

@[expose] def fallback : Prop := x.frontierRoutes.routes.fallback ∈ x.routeAnswer.mask

@[reducible, expose] def success (h : ¬ x.fallback) : x.frontierRoutes.RouteResult :=
  ⟨x.routeAnswer.mask,h,x.frontierRoutes.routes.answer_spec.2.1,x.frontierRoutes.routes.answer_spec.2.2.1⟩

@[expose] def charge : ℚ := (∑ i ∈ x.frontierRoutes.routes.visited x.routeAnswer.mask,x.frontierRoutes.score i) +
  2500 * x.a.G.cost x.a.d (x.frontierRoutes.selectedBypasses x.routeAnswer.mask)

lemma charge_nonneg : 0 ≤ x.charge := by
  apply add_nonneg (sum_nonneg fun i _ => x.frontierRoutes.score_nonneg i)
  apply mul_nonneg (by norm_num)
  exact sum_nonneg (fun e _ => x.a.hD e)

lemma charge_eq_budget (h : ¬ x.fallback) : x.charge = (x.frontierRoutes.decoded (x.success h)).budget := by
  let R := x.success h
  have hh := x.frontierRoutes.base_sum (x.frontierRoutes.routes.visited R.mask) (x.frontierRoutes.decoded R).members
    (x.frontierRoutes.decoded R).front (x.frontierRoutes.decoded R).boughtBypasses (x.frontierRoutes.decoded_expanded R)
  unfold charge ChosenFrontier.budget
  rw [← hh]

lemma comparison_charge {xF : Finset (Shore x.a.G)} (hF : x.a.G.frontier x.a.d x.a.C x.a.X x.a.table xF)
    (B : Edges x.a.G) (hB : x.a.G.joinsFrontier x.a.C x.a.X xF B)
    (hAllow : expandedMembers x.a.G x.a.heavyLabels x.a.C xF ⊆ x.a.allowed x.guess) :
    ¬ x.fallback ∧ x.charge ≤ (⟨x.a,xF,hF,B⟩ : ChosenFrontier).budget := by
  obtain ⟨U,L,hNo,hWalk,hOn,hCost⟩ := x.frontierRoutes.comparison_from_frontier
    (fun h => x.ranked_pivot h) hF B hB hAllow
  have h : ¬ x.fallback := fun hf => x.frontierRoutes.routes.answer_spec.2.2.2.1 hf ⟨U,L,hNo,hWalk,hOn⟩
  refine ⟨h,?_⟩
  rw [x.charge_eq_budget h]
  exact ((x.frontierRoutes.decoded_budget_le (x.success h)).trans
    (x.frontierRoutes.routes.answer_spec.2.2.2.2 U L hWalk hOn)).trans hCost

@[expose] def quality : ℚ := if x.fallback then 0 else -1 / (1 + x.charge)

lemma quality_neg (h : ¬ x.fallback) : x.quality < 0 := by
  rw [quality,ite_eq_right h]
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith only [x.charge_nonneg])

lemma quality_order {y : GuessJob} (hy : ¬ y.fallback) (h : x.quality ≤ y.quality) :
    ¬ x.fallback ∧ x.charge ≤ y.charge := by
  have hx : ¬ x.fallback := fun hf => by
    rw [quality,ite_eq_left hf] at h
    exact (y.quality_neg hy).not_ge h
  refine ⟨hx,?_⟩
  rw [quality,ite_eq_right hx,quality,ite_eq_right hy] at h
  have hh := (div_le_div_iff₀ (show (0 : ℚ) < 1+x.charge by linarith only [x.charge_nonneg])
    (show (0 : ℚ) < 1+y.charge by linarith only [y.charge_nonneg])).mp h
  linarith


structure RouteView where
  job : GuessJob
  mask : Finset job.frontierRoutes.routes.Transition

namespace RouteView
variable (x : RouteView)

@[reducible, expose] def visibleData : Word :=
  frameWord (⟨x.job.frontierRoutes.routes,x.mask⟩ : SegmentRoutes.Answer).visible x.job.rankData

@[expose] def failed : Prop := x.job.frontierRoutes.routes.fallback ∈ x.mask

@[expose] def total : ℚ := (∑ i ∈ x.job.frontierRoutes.routes.visited x.mask,x.job.frontierRoutes.score i) +
  2500 * x.job.a.G.cost x.job.a.d (x.job.frontierRoutes.selectedBypasses x.mask)

lemma total_nonneg : 0 ≤ x.total := by
  apply add_nonneg (sum_nonneg fun i _ => x.job.frontierRoutes.score_nonneg i)
  apply mul_nonneg (by norm_num)
  exact sum_nonneg (fun e _ => x.job.a.hD e)

@[expose] def value : ℚ := if x.failed then 0 else -1 / (1 + x.total)

private def visibleContext : WordQuery visibleData (context ∘ RouteView.job) :=
  (WordQuery.id visibleData).right.pipe (rankContext.reindex RouteView.job)

private def visibleParsed : WordQuery visibleData (fun x => x.job.a.parsed) :=
  visibleContext.pipe (contextParsed.reindex RouteView.job)

@[reducible, expose] def selectedCatalogue : MaskCatalogue where
  width := x.job.a.G.n
  size := (x.job.a.columns x.job.guess).card
  rows i := (x.job.columnRecord i).physical
  selected i := decide (i ∈ x.job.frontierRoutes.routes.visited x.mask) &&
    decide ((x.job.columnRecord i).physical.Nonempty)

private lemma selected_iff (i : x.job.Column) :
    i ∈ x.selectedCatalogue.selectedSet ↔
      i ∈ x.job.frontierRoutes.routes.visited x.mask ∧ (x.job.columnRecord i).physical.Nonempty := by
  simp only [MaskCatalogue.selectedSet,mem_filter,mem_univ,true_and,selectedCatalogue,Bool.and_eq_true_iff]
  exact and_congr (Iff.of_eq decide_eq_true_eq) (Iff.of_eq decide_eq_true_eq)

lemma selected_family : x.selectedCatalogue.family = x.job.frontierRoutes.selectedPhysical x.mask := by
  ext F
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    have hF : (x.job.columnRecord i).physical = F := he
    obtain ⟨hS,hNon⟩ := (x.selected_iff i).mp hi
    exact x.job.frontierRoutes.member_selectedPhysical.mpr
      ⟨(hF ▸ hNon).ne_empty,x.job.column i,mem_image_of_mem _ hS,(x.job.physical_eq i).symm.trans hF⟩
  · intro hm
    obtain ⟨hN,D,hD,he⟩ := x.job.frontierRoutes.member_selectedPhysical.mp hm
    obtain ⟨i,hi,hD'⟩ := mem_image.mp hD
    have hi' : x.job.column i = D := hD'
    have hEq : (x.job.columnRecord i).physical = F := (x.job.physical_eq i).trans (hi'.symm ▸ he)
    exact mem_image.mpr ⟨i,(x.selected_iff i).mpr ⟨hi,hEq.symm ▸ nonempty_iff_ne_empty.mpr hN⟩,hEq⟩

private abbrev PickJob := (x : RouteView) × x.job.Column

@[reducible] private def pickJob (r : PickJob) : Word :=
  frameWord (List.replicate r.2.val true) r.1.visibleData

private def pickedRecord : WordQuery pickJob (fun r => r.1.job.repRecord r.2) :=
  let raw := WordQuery.id pickJob
  (raw.left.pair raw.right.right).pipe (rankRecord.reindex (fun r : PickJob => ⟨r.1.job,r.2⟩))

private def fieldPhysical : WordQuery pickJob (fun r => setWord (r.1.job.columnRecord r.2).physical) :=
  pickedRecord.right.right.right.right.left

private def selectionBit : WordQuery pickJob (fun r => [r.1.selectedCatalogue.selected r.2]) :=
  let raw := WordQuery.id pickJob
  let seen := raw.left.maskBit (mask := fun r : PickJob => r.1.job.frontierRoutes.routes.visited r.1.mask)
    (i := fun r => r.2) raw.right.left.right.left
  let hasPart := (WordQuery.const pickJob (natWord 0)).compareNat fieldPhysical.maskTicks.natValue
  (seen.andBit hasPart).castOutput fun r => by
    have heq : decide (0 < (r.1.job.columnRecord r.2).physical.card) =
        decide ((r.1.job.columnRecord r.2).physical.Nonempty) := decide_eq_decide.mpr card_pos
    simp only [selectedCatalogue,heq]

private def visibleCount : WordQuery visibleData (fun x => List.replicate (x.job.a.columns x.job.guess).card true) :=
  (WordQuery.id visibleData).right.right.right.left

private def familyQuery : WordQuery visibleData (fun x => familyWord (x.job.frontierRoutes.selectedPhysical x.mask)) :=
  let raw := WordQuery.id visibleData
  let width := visibleParsed.left.vertexTicks (G := fun x : RouteView => x.job.a.G)
  let fields := visibleCount.pair raw
  let rows : WordQuery visibleData (fun x => x.selectedCatalogue.rowsWord) :=
    fields.indexedFramed (dataWord := visibleData) (entry := fun (x : RouteView) i => setWord (x.job.columnRecord i).physical) fieldPhysical
  let bits : WordQuery visibleData (fun x => setWord x.selectedCatalogue.selectedSet) :=
    (fields.indexed (dataWord := visibleData) (entry := fun (x : RouteView) i => [x.selectedCatalogue.selected i]) selectionBit).castOutput
      (fun x => by
        rw [flatten_ofFn_singleton]
        congr 1
        funext i
        by_cases h : x.selectedCatalogue.selected i = true <;> simp [MaskCatalogue.selectedSet,h])
  ((visibleCount.pair (width.pair (bits.pair rows))).pipe (MaskCatalogue.encodeFamily.reindex selectedCatalogue)).castOutput
    (fun x => congrArg familyWord x.selected_family)

private def bypassQuery : WordQuery visibleData (fun x => setWord (x.job.frontierRoutes.selectedBypasses x.mask)) :=
  let raw := WordQuery.id visibleData
  let m := visibleParsed.left.edgeTicks (G := fun x : RouteView => x.job.a.G)
  let U : WordQuery visibleData (fun x => setWord (x.job.frontierRoutes.routes.installed x.mask)) := raw.left.right.right
  (m.pair U).mapOutput Machine.takeCountedPrefix fun x =>
    Machine.runs_takeMaskPrefix (n := x.job.a.G.m) (x.job.frontierRoutes.routes.installed x.mask)

private def feesQuery : WordQuery visibleData (fun x => vectorWord x.job.frontierRoutes.score) :=
  let q : WordQuery pickJob (fun r => ratWord (r.1.job.frontierRoutes.score r.2)) :=
    pickedRecord.right.right.right.right.right.right.right.castOutput fun r => congrArg ratWord (r.1.job.record_price r.2)
  ((visibleCount.pair (WordQuery.id visibleData)).indexed (dataWord := visibleData)
    (entry := fun (x : RouteView) i => ratWord (x.job.frontierRoutes.score i)) q).castOutput fun _ => by
      simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private def chargeQuery : WordQuery visibleData (fun x => ratWord x.total) :=
  let raw := WordQuery.id visibleData
  let seen := raw.left.right.left
  let fees := seen.sumOn feesQuery
  let links := bypassQuery.sumOn visibleParsed.right.left
  let surcharge := (WordQuery.const visibleData (ratWord 2500)).mulRat links
  fees.addRat surcharge

private def qualityQuery : WordQuery visibleData (fun x => ratWord x.value) :=
  let raw := WordQuery.id visibleData
  let c := (WordQuery.const visibleData (ratWord 1)).addRat chargeQuery
  let q : WordQuery visibleData (fun x => ratWord (-1 / (1+x.total))) :=
    ((WordQuery.const visibleData (ratWord (-1))).pair c).mapOutput Machine.divideRat
      (fun x => Machine.runs_divideRat (-1) (1+x.total) (show (0 : ℚ) < 1+x.total by linarith only [x.total_nonneg]).ne')
  (raw.left.left.choose (WordQuery.const visibleData (ratWord 0)) q).castOutput fun x => by
    have hEq : decide (x.job.frontierRoutes.routes.fallback ∈ x.mask) = decide x.failed :=
      decide_eq_decide.mpr Iff.rfl
    simp only [hEq,decide_eq_true_eq,value]
    split <;> rfl

@[expose] def answerRecord : Word :=
  frameWord [decide x.failed] (frameWord (ratWord x.value)
    (frameWord (familyWord (x.job.frontierRoutes.selectedPhysical x.mask))
      (setWord (x.job.frontierRoutes.selectedBypasses x.mask))))

def viewQuery : WordQuery visibleData answerRecord :=
  let raw := WordQuery.id visibleData
  let flag : WordQuery visibleData (fun x => [decide x.failed]) :=
    raw.left.left.castOutput fun x => congrArg (fun b => [b]) (decide_eq_decide.mpr Iff.rfl)
  flag.pair (qualityQuery.pair (familyQuery.pair bypassQuery))


end RouteView

@[reducible, expose] def view : RouteView := ⟨x,x.routeAnswer.mask⟩
@[reducible, expose] def answerRecord : Word := x.view.answerRecord

private def visibleQuery : WordQuery word (RouteView.visibleData ∘ view) :=
  let q := contextQuery.pipe columnDataQuery |>.pipe cutDataQuery |>.pipe repDataQuery |>.pipe pivotQuery |>.pipe rankDataQuery
  let vis := q.pipe routeInputQuery |>.pipe (SegmentRoutes.optimizeVisible.reindex (fun x : GuessJob => x.frontierRoutes.routes))
  vis.pair q

def answerQuery : WordQuery word answerRecord :=
  visibleQuery.pipe (RouteView.viewQuery.reindex view)

end WeightedECSS.Frontier.FrontierInput.GuessJob
