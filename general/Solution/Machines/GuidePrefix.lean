module

public import Solution.Machines.WordQueries
import Solution.Ascending.ResetInput
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.TrimSuffix
import Solution.Machines.UnaryLookups

/-! Read or drop a guide immediately after an input graph. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

def Machine.dropGraphGuide : Machine :=
  (Machine.edgeCount.pairOutput Machine.dropGraph).compose Machine.dropRatWords

theorem Machine.runs_dropGraphGuide (G : Graph) (g : Guide G) (tail : Word) :
    Machine.dropGraphGuide.runs (graphWord G ++ (guideWord g ++ tail)) tail := by
  let body := guideWord g ++ tail
  have hd := Machine.runs_dropGraph G body
  have hc := Machine.runs_edgeCount G body
  have h := Machine.runs_dropRatWords (List.ofFn g) tail G.m (by simp)
  rw [show (List.ofFn g).drop G.m = [] by simp,List.flatMap_nil,List.nil_append] at h
  have hg : Machine.dropRatWords.runs (frameWord (List.replicate G.m true) body) tail := by
    simpa only [body,guideWord_flatMap,List.length_ofFn] using h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hc hd) hg

def Machine.graphGuide : Machine :=
  (Machine.dropGraphGuide.pairOutput Machine.dropGraph).compose Machine.trimSuffix

theorem Machine.runs_graphGuide (G : Graph) (g : Guide G) (tail : Word) :
    Machine.graphGuide.runs (graphWord G ++ (guideWord g ++ tail)) (guideWord g) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_dropGraphGuide G g tail)
    (Machine.runs_dropGraph G (guideWord g ++ tail))) (Machine.runs_trimSuffix tail (guideWord g) tail rfl)

end WeightedECSS
