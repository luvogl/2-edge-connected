module

public import Solution.Normalization.QuotientRows
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryLookups

/-! A quotient label is retained exactly when its two endpoint indices differ. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS
open Graph

private def keepQuotientRow : Machine :=
  let index := Machine.keepFrameContext
  let table := Machine.takeFramePayload
  let row := (index.pairOutput table).compose Machine.batchAt
  let first := row.compose Machine.keepFrameContext
  let second := (row.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  ((first.pairOutput second).compose Machine.equalNat).negateBit

private theorem runs_keepQuotientRow (G : Graph) (e : E G) :
    keepQuotientRow.runs (frameWord (List.replicate e.val true) (wordBatch (quotientRows G)))
      [decide (e ∈ G.keptLabels)] := by
  let a := natWord (G.quotientEnds e).1.val
  let b := natWord (G.quotientEnds e).2.val
  let c := ratWord (G.c e)
  let i := List.replicate e.val true
  let t := wordBatch (quotientRows G)
  let input := frameWord i t
  have hget := Machine.runs_batchAt (quotientRows G) e.val (by simp [quotientRows])
  simp only [quotientRows,List.getElem_ofFn,Fin.eta] at hget
  have hrow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_keepFrameContext i t) (Machine.runs_takeFramePayload i t)) hget
  have ha := Machine.runs_compose _ _ _ _ _ hrow (Machine.runs_keepFrameContext a (frameWord b c))
  have hLast := Machine.runs_compose _ _ _ _ _ hrow (Machine.runs_takeFramePayload a (frameWord b c))
  have hb := Machine.runs_compose _ _ _ _ _ hLast (Machine.runs_keepFrameContext b c)
  have he := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ ha hb)
    (Machine.runs_equalNat (G.quotientEnds e).1.val (G.quotientEnds e).2.val)
  have hbit : (!decide ((G.quotientEnds e).1.val = (G.quotientEnds e).2.val)) =
      decide (e ∈ G.keptLabels) := by
    simp [G.keptLabels_iff,Fin.val_inj]
  simpa only [keepQuotientRow,hbit,input,i,t] using Machine.runs_negateBit _ he

def Machine.keptEdgeMask : Machine :=
  (Machine.edgeCount.pairOutput Machine.readQuotientRows).compose (Machine.indexedBatch keepQuotientRow)

theorem Machine.runs_keptEdgeMask (G : Graph) :
    Machine.keptEdgeMask.runs (graphWord G) (setWord G.keptLabels) := by
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have h := Machine.runs_indexedBatch keepQuotientRow G.m (wordBatch (quotientRows G))
    (fun e => [decide (e ∈ G.keptLabels)]) (runs_keepQuotientRow G)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_readQuotientRows G)) h

end WeightedECSS
