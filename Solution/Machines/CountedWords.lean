module

public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations

/-! Read a prefix of a supplied unary length. -/

public section
set_option autoImplicit false

namespace BoundedWeights

/-- The payload starts with the fragment whose length is in the outer frame. -/
noncomputable def Machine.frameCountedPrefix : Machine :=
  Machine.contextUnaryField.concatOutput Machine.takeFramePayload

theorem Machine.runs_frameCountedPrefix (front rest : Word) :
    Machine.frameCountedPrefix.runs (frameWord (List.replicate front.length true) (front ++ rest))
      (frameWord front rest) := by
  have h := Machine.runs_concatOutput _ _ _ _ _
    (Machine.runs_contextUnaryField front.length (front ++ rest))
    (Machine.runs_takeFramePayload (List.replicate front.length true) (front ++ rest))
  simpa only [Machine.frameCountedPrefix,unaryIndexWord,frameWord,List.append_assoc,List.singleton_append] using h

noncomputable def Machine.takeCountedPrefix : Machine := Machine.frameCountedPrefix.compose Machine.keepFrameContext

theorem Machine.runs_takeCountedPrefix (front rest : Word) :
    Machine.takeCountedPrefix.runs (frameWord (List.replicate front.length true) (front ++ rest)) front :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_frameCountedPrefix front rest) (Machine.runs_keepFrameContext front rest)

noncomputable def Machine.dropCountedPrefix : Machine := Machine.frameCountedPrefix.compose Machine.takeFramePayload

theorem Machine.runs_dropCountedPrefix (front rest : Word) :
    Machine.dropCountedPrefix.runs (frameWord (List.replicate front.length true) (front ++ rest)) rest :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_frameCountedPrefix front rest) (Machine.runs_takeFramePayload front rest)

end BoundedWeights
