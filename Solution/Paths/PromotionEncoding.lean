module

public import Solution.Rounding.OracleRegime
import Solution.Graph.RepriceEncoding
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalMask
import Solution.Paths.Promotion
import Solution.Paths.TrimmingMachine

/-! Apply path reduction to the rational guide and its graph prices. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

@[expose] def promotedInput (a : OracleInput) (R : Edges a.G) : OracleInput :=
  ⟨a.G.promote R,fun e => if e ∈ R then 1 else a.guide e,a.budget⟩

lemma promotedInput_point (a : OracleInput) (R : Edges a.G) :
    realPoint (a.promotedInput R).guide = a.G.extend R (realPoint a.guide) := by
  funext e
  change E a.G at e
  rw [extend_value a.G R _ e]
  simp only [promotedInput,realPoint]
  split_ifs <;> first | contradiction | norm_num

private abbrev PromotionInput := (a : OracleInput) × Edges a.G

private def promotionWord (x : PromotionInput) : Word := frameWord (setWord x.2) x.1.word

private def promoteQuery : WordQuery promotionWord (fun x => (promotedInput x.1 x.2).word) :=
  let f := WordQuery.id promotionWord
  let old := f.right
  let width := old.pipe (edgeSize.reindex Sigma.fst)
  let graphField := old.pipe (graph.reindex Sigma.fst)
  let prices := width.replaceRatOnMask f.left (old.pipe (prices.reindex Sigma.fst)) 1
  let guide := width.replaceRatOnMask f.left (old.pipe (guideValues.reindex Sigma.fst)) 1
  let budget := old.pipe (budgetField.reindex Sigma.fst)
  let edited := (graphField.pair prices).mapOutput Machine.repriceGraph fun x => by
    have nonneg (e : E x.1.G) : 0 ≤ (if e ∈ x.2 then (1 : ℚ) else x.1.G.c e) := by split <;> first | exact zero_le_one | exact x.1.G.nonneg e
    have h := Machine.runs_repriceGraph x.1.G (fun e => if e ∈ x.2 then 1 else x.1.G.c e) nonneg
    have he : x.1.G.reprice (fun e => if e ∈ x.2 then 1 else x.1.G.c e) nonneg = x.1.G.promote x.2 := rfl
    rwa [he] at h
  (edited.append (guide.append budget)).castOutput fun x => by
    simp only [word,promotedInput,vectorWord,guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
    congr 3
    apply congrArg List.ofFn
    funext e
    split <;> split <;> first | rfl | contradiction

def promoteForPaths : Machine :=
  let trim := (graph.append guideVector).machine.compose Machine.trimPaths
  (trim.pairOutput Machine.identityWord).compose promoteQuery.machine

theorem runs_promoteForPaths (a : OracleInput) (K : ℚ) (hx : a.G.context K (realPoint a.guide))
    (hs : a.G.slack (realPoint a.guide)/a.G.z (realPoint a.guide) < gamma K)
    (hδ : a.G.delta (realPoint a.guide) < gamma K) :
    ∃ R, let p := a.promotedInput R
      promoteForPaths.runs a.word p.word ∧ p.G.pathContext K (realPoint p.guide) ∧
      p.G.z (realPoint p.guide) ≤ (1+2*gamma K)*a.G.z (realPoint a.guide) ∧
      ∀ H, p.G.purchase H → a.G.purchase (H ∩ a.G.links) ∧ a.G.price (H ∩ a.G.links) ≤ p.G.price H := by
  obtain ⟨R,_,hR,_,hPath,_,_,hz,_,hLift⟩ := Machine.runs_pathReduction a.G K a.guide hx hs hδ
  let p := a.promotedInput R
  have hPoint := promotedInput_point a R
  have hTrim := Machine.runs_compose _ _ _ _ _ ((graph.append guideVector).runs a) hR
  exact ⟨R,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ hTrim (Machine.runs_identityWord a.word))
    (promoteQuery.runs ⟨a,R⟩),hPoint.symm ▸ hPath,hPoint.symm ▸ hz,hLift⟩

end BoundedWeights.OracleInput
