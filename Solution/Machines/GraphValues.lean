module

public import Solution.Machines.GraphRows
public import Solution.Optimization.VectorArithmetic
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups

/-! Read the rational price of each labelled graph edge. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def graphPriceEntry : Machine :=
  Machine.edgeRowAt.compose (Machine.dropNatWord.compose Machine.dropNatWord)

private theorem runs_graphPriceEntry (G : Graph) (tail : Word) (e : E G) :
    graphPriceEntry.runs (frameWord (List.replicate e.val true) ((List.finRange G.m).flatMap (edgeRowWord G) ++ tail))
      (ratWord (G.c e)) := by
  have h := Machine.runs_edgeRowAt G (List.finRange G.m) tail e.val (by simp)
  have he : (List.finRange G.m)[e.val]'(by simp) = e := Fin.ext (by simp)
  rw [he] at h
  have hSkip := Machine.runs_compose _ _ _ _ _
    (Machine.runs_dropNatWord (G.ends e).1.val (natWord (G.ends e).2.val ++ ratWord (G.c e)))
    (Machine.runs_dropNatWord (G.ends e).2.val (ratWord (G.c e)))
  simpa only [graphPriceEntry,edgeRowWord,List.append_assoc] using
    Machine.runs_compose _ _ _ _ _ (by simpa only [edgeRowWord,List.append_assoc] using h) hSkip

noncomputable def Machine.graphPriceVector : Machine :=
  (Machine.edgeCount.pairOutput Machine.dropGraphHeader).compose (Machine.indexedBatch graphPriceEntry)

theorem Machine.runs_graphPriceVector (G : Graph) (tail : Word) :
    Machine.graphPriceVector.runs (graphWord G ++ tail) (vectorWord G.c) := by
  have hRows := Machine.runs_dropGraphHeader G tail
  have hRowsEq : (List.ofFn fun e : E G => natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten =
      (List.finRange G.m).flatMap (edgeRowWord G) := by
    simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    rfl
  rw [hRowsEq] at hRows
  have hArgs := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_edgeCount G tail) hRows
  have hPrices := Machine.runs_indexedBatch graphPriceEntry G.m _ _ (runs_graphPriceEntry G tail)
  simpa only [graphPriceVector,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hArgs hPrices

end BoundedWeights
