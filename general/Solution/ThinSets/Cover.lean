module

public import Model

public section
noncomputable section

namespace WeightedECSS.Graph

open Finset

@[expose] def covers (G : Graph) (T : Edges G) (U : Finset (Edges G)) : Prop :=
  T ⊆ U.biUnion id

end WeightedECSS.Graph
