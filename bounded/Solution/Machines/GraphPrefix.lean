module

public import Model
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.TrimSuffix
import Solution.Machines.WordTransforms

/-! Retain the graph before a word of further inputs. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.graphPrefix : Machine :=
  (Machine.dropGraph.pairOutput Machine.identityWord).compose Machine.trimSuffix

theorem Machine.runs_graphPrefix (G : Graph) (suffix : Word) :
    Machine.graphPrefix.runs (graphWord G ++ suffix) (graphWord G) :=
  Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_dropGraph G suffix)
      (Machine.runs_identityWord (graphWord G ++ suffix)))
    (Machine.runs_trimSuffix suffix (graphWord G) suffix rfl)

end BoundedWeights
