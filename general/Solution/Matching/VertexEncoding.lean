module

public import Solution.Matching.FaceProbe
import all Solution.Matching.VertexFace
import all Solution.Matching.ResidualLine
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionLPEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Machines.QueryFields
import Solution.Machines.Composition
import Solution.Optimization.ExactLPBridge

/-! Read the residual, known rows, and classified direction in a vertex walk. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS

namespace WeightedECSS.ExactLP

private def faceStateWord (G : Instance) (p : FacePoint G.m) (known : FaceRows G.n G.m) : Word :=
  frameWord (matchingResidualInputWord G p) (matchingDirectionKnownRowsWord G known)

private structure FaceState where
  G : Instance
  p : FacePoint G.m
  known : FaceRows G.n G.m

private def FaceState.word (a : FaceState) : Word := faceStateWord a.G a.p a.known

private def faceDirectionInput : WordQuery FaceState.word (fun a => matchingDirectionSearchWord a.G a.known) :=
  let raw := WordQuery.id FaceState.word
  raw.left.left.pair raw.right

private structure FaceDirectionPacket where
  state : FaceState
  x : Point state.G

private def FaceDirectionPacket.flagWord (b : FaceDirectionPacket) : Word := [decide (b.x = 0)]

private def FaceDirectionPacket.classifiedWord (b : FaceDirectionPacket) : Word :=
  frameWord b.flagWord (pointWord b.x)

private def FaceDirectionPacket.word (b : FaceDirectionPacket) : Word := frameWord b.classifiedWord b.state.word

private def FaceDirectionPacket.direction (b : FaceDirectionPacket) : FacePoint b.state.G.m :=
  matchingResidual 0 b.x

private def faceLineQuery : WordQuery FaceDirectionPacket.word
    (fun a => residualLineWord a.state.G a.state.p a.direction) :=
  let raw := WordQuery.id FaceDirectionPacket.word
  (WordQuery.const FaceDirectionPacket.word (WeightedECSS.ratWord 0)).pair (raw.left.right.pair raw.right.left)

private def faceDirectionPrepare : WeightedECSS.Machine :=
  (faceDirectionInput.machine.compose matchingClassifiedDirectionMachine.toMachine).pairOutput WeightedECSS.Machine.identityWord

private theorem runs_faceDirectionPrepare (a : FaceState) (x : Point a.G)
    (h : matchingClassifiedDirectionMachine.computes (matchingDirectionSearchWord a.G a.known)
      (frameWord [decide (x = 0)] (pointWord x))) :
    faceDirectionPrepare.runs a.word (FaceDirectionPacket.word ⟨a,x⟩) := by
  exact WeightedECSS.Machine.runs_pairOutput _ _ a.word _ _
    (WeightedECSS.Machine.runs_compose _ _ _ _ _ (faceDirectionInput.runs a)
      (matchingClassifiedDirectionMachine.runs_toMachine h))
    (WeightedECSS.Machine.runs_identityWord a.word)

private structure FaceProbePacket where
  packet : FaceDirectionPacket
  row : Option (MatchingConeRow (Fin packet.state.G.n) (Fin packet.state.G.m))

private def FaceProbePacket.replyWord (a : FaceProbePacket) : Word := matchingSeparationReplyWord a.packet.state.G a.row

private def FaceProbePacket.word (a : FaceProbePacket) : Word := frameWord a.replyWord a.packet.word

private abbrev FaceRowPacket := (b : FaceDirectionPacket) × MatchingConeRow (Fin b.state.G.n) (Fin b.state.G.m)

private def faceRowPacketWord (a : FaceRowPacket) : Word := FaceProbePacket.word ⟨a.1,some a.2⟩

private def faceRecordRow : WordQuery faceRowPacketWord
    (fun a => faceStateWord a.1.state.G a.1.state.p (a.2 :: a.1.state.known)) :=
  let raw := WordQuery.id faceRowPacketWord
  let stored := raw.left.frame
  let rows := raw.right.right.right
  let keep := raw.right.right.left
  (keep.pair (stored.append rows)).castOutput fun _ => rfl

end WeightedECSS.ExactLP
