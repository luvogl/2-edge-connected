module

public import Solution.ThinSets.CoverEdgeFacts
import Solution.Machines.MaskTests

/-! Read which shadows are legal at a vertex and which shadows cross an edge. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

private abbrev VertexShadow := (v : CoverVertex) × v.1.G.ShadowIndex

private def atVertexShadow (x : VertexShadow) : Word :=
  frameWord (List.replicate x.2.val true) (coverVertexWord x.1)

private def activeAtVertex : WordQuery atVertexShadow (fun x =>
    [decide (x.1.1.G.shadowActive x.1.1.T x.2 ∧ ∃ e ∈ x.1.1.G.shadowPath x.1.1.T x.2, x.1.1.G.incident x.1.2 e)]) :=
  let fields := WordQuery.id atVertexShadow
  let shadow := tableShadow (a := fun x => x.1.1) (i := Sigma.snd) fields.right.right fields.left
  let incident := fields.right.pipe (incidentEdgeMask.reindex (fun x : VertexShadow => x.1))
  let disjoint := (shadow.left.pair incident).mapOutput Machine.disjointMasks (fun x =>
    Machine.runs_disjointMasks (x.1.1.G.shadowPath x.1.1.T x.2) (x.1.1.incidentEdges x.1.2))
  (shadow.right.left.andBit disjoint.notBit).castOutput fun x => by
    apply congrArg (fun b : Bool => [b])
    rw [← decide_not,← Bool.decide_and,decide_eq_decide,Finset.not_disjoint_iff]
    simp only [incidentEdges,mem_filter,mem_univ,true_and]

private def coversIncoming : WordQuery atVertexShadow (fun x =>
    [decide (∃ e ∈ x.1.1.T, (x.1.1.G.rootEnds x.1.1.T x.1.1.r e).2 = x.1.2 ∧
      (∃ P ∈ x.1.1.U, e ∈ P) ∧ e ∈ x.1.1.G.shadowPath x.1.1.T x.2)]) :=
  let fields := WordQuery.id atVertexShadow
  let shadow := tableShadow (A := VertexShadow) (a := fun x => x.1.1) (i := Sigma.snd) fields.right.right fields.left
  let entering := fields.right.pipe (referenceEdgeMask.reindex (fun x : VertexShadow => x.1))
  let disjoint : WordQuery atVertexShadow (fun x => [decide (Disjoint (x.1.1.referenceEdges x.1.2)
      (x.1.1.G.shadowPath x.1.1.T x.2))]) := (entering.pair shadow.left).mapOutput Machine.disjointMasks (fun x =>
    Machine.runs_disjointMasks (x.1.1.referenceEdges x.1.2) (x.1.1.G.shadowPath x.1.1.T x.2))
  disjoint.notBit.castOutput fun x => by
    apply congrArg (fun b : Bool => [b])
    rw [← decide_not,decide_eq_decide,Finset.not_disjoint_iff]
    simp only [referenceEdges,mem_filter,mem_univ,true_and,and_assoc]

def allowedShadowMask : WordQuery coverVertexWord (fun v => setWord (v.1.allowedShadows v.2)) :=
  let parts := WordQuery.id coverVertexWord
  WordQuery.writeMask (n := fun v : CoverVertex => v.1.G.n*v.1.G.n) (dataWord := coverVertexWord)
    (p := fun v i => v.1.G.shadowActive v.1.T i ∧ ∃ e ∈ v.1.G.shadowPath v.1.T i, v.1.G.incident v.2 e)
    ((tableShadowSize (a := Sigma.fst) parts.right).pair parts) activeAtVertex

def incomingShadowMask : WordQuery coverVertexWord (fun v => setWord (v.1.incomingShadows v.2)) :=
  let parts := WordQuery.id coverVertexWord
  WordQuery.writeMask (n := fun v : CoverVertex => v.1.G.n*v.1.G.n) (dataWord := coverVertexWord)
    (p := fun v i => ∃ e ∈ v.1.T, (v.1.G.rootEnds v.1.T v.1.r e).2 = v.2 ∧
      (∃ P ∈ v.1.U, e ∈ P) ∧ e ∈ v.1.G.shadowPath v.1.T i)
    ((tableShadowSize (a := Sigma.fst) parts.right).pair parts) coversIncoming

private abbrev EdgeShadow := (e : CoverEdge) × e.1.G.ShadowIndex

private def atEdgeShadow (x : EdgeShadow) : Word := frameWord (List.replicate x.2.val true) (coverEdgeWord x.1)

private def crossesEdge : WordQuery atEdgeShadow (fun x => [decide (x.1.2 ∈ x.1.1.G.shadowPath x.1.1.T x.2)]) :=
  let parts := WordQuery.id atEdgeShadow
  let shadow := tableShadow (A := EdgeShadow) (a := fun x => x.1.1) (i := Sigma.snd) parts.right.right parts.left
  WordQuery.maskBit (A := EdgeShadow) (n := fun x => x.1.1.G.m) (i := fun x => x.1.2)
    (mask := fun x => x.1.1.G.shadowPath x.1.1.T x.2) parts.right.left shadow.left

def crossingShadowMask : WordQuery coverEdgeWord (fun e => setWord (e.1.crossingShadows e.2)) :=
  let parts := WordQuery.id coverEdgeWord
  WordQuery.writeMask (n := fun e : CoverEdge => e.1.G.n*e.1.G.n) (dataWord := coverEdgeWord)
    (p := fun e i => e.2 ∈ e.1.G.shadowPath e.1.T i)
    ((tableShadowSize (a := Sigma.fst) parts.right).pair parts) crossesEdge

end BoundedWeights.ThinInput
