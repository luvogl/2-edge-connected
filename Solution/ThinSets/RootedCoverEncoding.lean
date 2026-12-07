module

public import Solution.ThinSets.ShadowPathsEncoding
import Solution.Machines.FlagCounts
import Solution.Machines.MaskRanks

/-! Orient tree-edge records by comparing root-path lengths. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

@[expose] def rootPairWord (a : ThinInput) (e : E a.G) : Word :=
  let uv := a.G.rootEnds a.T a.r e
  frameWord (List.replicate uv.1.val true) (List.replicate uv.2.val true)

private def orientationData (a : ThinInput) : Word :=
  frameWord (wordBatch (List.ofFn fun v : V a.G => setWord (a.G.path a.T a.r v))) a.word

private def orientationInput (x : (a : ThinInput) × E a.G) : Word :=
  frameWord (List.replicate x.2.val true) (orientationData x.1)

private def orientationEntry : WordQuery orientationInput (fun x => x.1.rootPairWord x.2) :=
  let parts := WordQuery.id orientationInput
  let paths := parts.right.left
  let edge := (parts.left.pair parts.right.right).pipe edgeEndpoints
  let leftPath := WordQuery.batchLookup (n := fun x : (a : ThinInput) × E a.G => x.1.G.n)
    (i := fun x => (x.1.G.ends x.2).1) (record := fun x v => setWord (x.1.G.path x.1.T x.1.r v)) edge.left paths
  let rightPath := WordQuery.batchLookup (n := fun x : (a : ThinInput) × E a.G => x.1.G.n)
    (i := fun x => (x.1.G.ends x.2).2) (record := fun x v => setWord (x.1.G.path x.1.T x.1.r v)) edge.right paths
  let leftDepth : WordQuery orientationInput (fun x => natWord (x.1.G.rootDepth x.1.T x.1.r (x.1.G.ends x.2).1)) :=
    leftPath.mapOutput Machine.countFlags (fun x => by
      simpa only [setWord_countP,Graph.rootDepth] using Machine.runs_countFlags (setWord (x.1.G.path x.1.T x.1.r (x.1.G.ends x.2).1)))
  let rightDepth : WordQuery orientationInput (fun x => natWord (x.1.G.rootDepth x.1.T x.1.r (x.1.G.ends x.2).2)) :=
    rightPath.mapOutput Machine.countFlags (fun x => by
      simpa only [setWord_countP,Graph.rootDepth] using Machine.runs_countFlags (setWord (x.1.G.path x.1.T x.1.r (x.1.G.ends x.2).2)))
  (leftDepth.compareNat rightDepth).choose edge (edge.right.pair edge.left) |>.castOutput fun x => by
    unfold rootPairWord Graph.rootEnds
    rcases hEnds : x.1.G.ends x.2 with ⟨u,v⟩
    by_cases h : x.1.G.rootDepth x.1.T x.1.r u < x.1.G.rootDepth x.1.T x.1.r v <;>
      simp [h,endpointFrame,Graph.arcEnds,hEnds]

def rootedEdges : WordQuery word (fun a => wordBatch (List.ofFn a.rootPairWord)) :=
  WordQuery.indexedFramed (n := fun a : ThinInput => a.G.m) (dataWord := orientationData)
    (entry := rootPairWord) (edgeSize.pair (rootPaths.pair (WordQuery.id word))) orientationEntry

end BoundedWeights.ThinInput
