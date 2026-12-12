module

public import Solution.ThinSets.CoverTables

/-! Compute incident edges and shared reference-path membership. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

@[expose] def incidentEdges (a : ThinInput) (v : V a.G) : Edges a.G :=
  univ.filter (a.G.incident v)

@[expose] def referenceEdges (a : ThinInput) (v : V a.G) : Edges a.G :=
  univ.filter fun e => e ∈ a.T ∧ (a.G.rootEnds a.T a.r e).2 = v ∧ ∃ P ∈ a.U, e ∈ P

abbrev CoverVertex := (a : ThinInput) × V a.G
abbrev CoverEdge := (a : ThinInput) × E a.G

@[expose] def coverVertexWord (x : CoverVertex) : Word :=
  frameWord (List.replicate x.2.val true) x.1.coverTableWord

@[expose] def coverEdgeWord (x : CoverEdge) : Word :=
  frameWord (List.replicate x.2.val true) x.1.coverTableWord

private abbrev EdgePair := (a : ThinInput) × E a.G × E a.G

private def pairEdgesWord (x : EdgePair) : Word :=
  frameWord (List.replicate x.2.1.val true) (frameWord (List.replicate x.2.2.val true) x.1.coverTableWord)

private abbrev BackupEdgePair := (p : EdgePair) × Fin p.1.U.card

private def backupMembership :
    WordQuery (fun x : (p : EdgePair) × Fin p.1.U.card =>
      frameWord (List.replicate x.2.val true) (pairEdgesWord x.1))
      (fun x => [decide (x.1.2.1 ∈ (x.1.1.referenceAt x.2).val ∧
        x.1.2.2 ∈ (x.1.1.referenceAt x.2).val)]) :=
  let parts := WordQuery.id (fun x : (p : EdgePair) × Fin p.1.U.card =>
    frameWord (List.replicate x.2.val true) (pairEdgesWord x.1))
  let table := parts.right.right.right
  let mask := (tableBackup (A := BackupEdgePair) (a := fun x => x.1.1) (j := Sigma.snd) table parts.left).left
  let b1 := WordQuery.maskBit (n := fun x => x.1.1.G.m) (i := fun x => x.1.2.1)
    (mask := fun x => (x.1.1.referenceAt x.2).val) parts.right.left mask
  let b2 := WordQuery.maskBit (n := fun x => x.1.1.G.m) (i := fun x => x.1.2.2)
    (mask := fun x => (x.1.1.referenceAt x.2).val) parts.right.right.left mask
  (b1.andBit b2).castOutput (fun x => by simp only [Bool.decide_and])

private def edgePairInBackup : WordQuery pairEdgesWord (fun x => [decide (∃ P ∈ x.1.U, x.2.1 ∈ P ∧ x.2.2 ∈ P)]) :=
  let parts := WordQuery.id pairEdgesWord
  let count := tableBackupSize (a := fun x => x.1) parts.right.right
  (WordQuery.checkExists (n := fun x : EdgePair => x.1.U.card) (dataWord := pairEdgesWord)
    (p := fun x j => x.2.1 ∈ (x.1.referenceAt j).val ∧ x.2.2 ∈ (x.1.referenceAt j).val)
    (count.pair parts) backupMembership).castOutput fun x => by
      apply congrArg (fun b : Bool => [b])
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨j,he,hf⟩
        exact ⟨(x.1.referenceAt j).val,(x.1.referenceAt j).property,he,hf⟩
      · rintro ⟨P,hP,he,hf⟩
        obtain ⟨j,hj⟩ := x.1.referenceAt_surjective ⟨P,hP⟩
        exact ⟨j,hj.symm ▸ he,hj.symm ▸ hf⟩

def edgeInBackup : WordQuery coverEdgeWord (fun x => [decide (∃ P ∈ x.1.U, x.2 ∈ P)]) :=
  let parts := WordQuery.id coverEdgeWord
  ((parts.left.pair (parts.left.pair parts.right)).pipe
    (edgePairInBackup.reindex (fun x : CoverEdge => ⟨x.1,x.2,x.2⟩))).castOutput fun x => by
      simp only [Function.comp_apply,and_self]

private abbrev VertexEdge := (u : CoverVertex) × E u.1.G

private def vertexEdgeWord (x : VertexEdge) : Word :=
  frameWord (List.replicate x.2.val true) (coverVertexWord x.1)

private def incidentAtEdge : WordQuery vertexEdgeWord (fun x => [decide (x.1.1.G.incident x.1.2 x.2)]) :=
  let parts := WordQuery.id vertexEdgeWord
  let edge := tableRootedEdge (a := fun x => x.1.1) (e := Sigma.snd) parts.right.right parts.left
  let v := parts.right.left.natValue
  ((edge.left.natValue.eqNat v).orBit (edge.right.natValue.eqNat v)).castOutput fun x => by
    apply congrArg (fun b : Bool => [b])
    rw [← Bool.decide_or,decide_eq_decide]
    simpa only [Fin.val_inj] using (x.1.1.G.rootEnds_incident x.1.1.T x.1.1.r x.2 x.1.2).symm

private def referenceAtEdge : WordQuery vertexEdgeWord
    (fun x => [decide (x.2 ∈ x.1.1.T ∧ (x.1.1.G.rootEnds x.1.1.T x.1.1.r x.2).2 = x.1.2 ∧
      ∃ P ∈ x.1.1.U, x.2 ∈ P)]) :=
  let parts := WordQuery.id vertexEdgeWord
  let table := parts.right.right
  let edge := tableRootedEdge (a := fun x => x.1.1) (e := Sigma.snd) table parts.left
  let v := parts.right.left.natValue
  let inTree := WordQuery.maskBit (n := fun x => x.1.1.G.m) (i := Sigma.snd) (mask := fun x => x.1.1.T)
    parts.left (tableTree (A := VertexEdge) (a := fun x => x.1.1) table)
  let inBackup := (parts.left.pair table).pipe (edgeInBackup.reindex (fun x : VertexEdge => ⟨x.1.1,x.2⟩))
  (inTree.andBit ((edge.right.natValue.eqNat v).andBit inBackup)).castOutput fun _ => by
    simp only [Fin.val_inj,Bool.decide_and]

def incidentEdgeMask : WordQuery coverVertexWord (fun x => setWord (x.1.incidentEdges x.2)) :=
  let parts := WordQuery.id coverVertexWord
  WordQuery.writeMask (n := fun x : CoverVertex => x.1.G.m) (dataWord := coverVertexWord)
    (p := fun x e => x.1.G.incident x.2 e) ((tableEdgeSize (a := Sigma.fst) parts.right).pair parts) incidentAtEdge

def referenceEdgeMask : WordQuery coverVertexWord (fun x => setWord (x.1.referenceEdges x.2)) :=
  let parts := WordQuery.id coverVertexWord
  WordQuery.writeMask (n := fun x : CoverVertex => x.1.G.m) (dataWord := coverVertexWord)
    (p := fun x e => e ∈ x.1.T ∧ (x.1.G.rootEnds x.1.T x.1.r e).2 = x.2 ∧ ∃ P ∈ x.1.U, e ∈ P)
    ((tableEdgeSize (a := Sigma.fst) parts.right).pair parts) referenceAtEdge

private abbrev EdgeEdge := (u : CoverEdge) × E u.1.G

private def edgeEdgeWord (x : EdgeEdge) : Word := frameWord (List.replicate x.2.val true) (coverEdgeWord x.1)

private def repeatedBackupEntry : WordQuery edgeEdgeWord (fun x =>
    [decide (x.2 ∈ x.1.1.T ∧ (x.1.1.G.rootEnds x.1.1.T x.1.1.r x.2).2 =
      (x.1.1.G.rootEnds x.1.1.T x.1.1.r x.1.2).1 ∧ ∃ P ∈ x.1.1.U, x.1.2 ∈ P ∧ x.2 ∈ P)]) :=
  let parts := WordQuery.id edgeEdgeWord
  let dataWord := parts.right.right
  let e := tableRootedEdge (a := fun x => x.1.1) (e := fun x => x.1.2) dataWord parts.right.left
  let f := tableRootedEdge (a := fun x => x.1.1) (e := Sigma.snd) dataWord parts.left
  let together := (parts.right.left.pair (parts.left.pair dataWord)).pipe
    (edgePairInBackup.reindex (fun x : EdgeEdge => ⟨x.1.1,x.1.2,x.2⟩))
  let inTree := WordQuery.maskBit (n := fun x => x.1.1.G.m) (i := Sigma.snd) (mask := fun x => x.1.1.T)
    parts.left (tableTree (A := EdgeEdge) (a := fun x => x.1.1) dataWord)
  (inTree.andBit ((f.right.natValue.eqNat e.left.natValue).andBit together)).castOutput fun _ => by
    simp only [Fin.val_inj,Bool.decide_and]

def repeatedBackupFlag : WordQuery coverEdgeWord (fun x => [decide (x.1.repeatedBackup x.2)]) :=
  let parts := WordQuery.id coverEdgeWord
  (WordQuery.checkExists (n := fun x : CoverEdge => x.1.G.m) (dataWord := coverEdgeWord)
    (p := fun x f => f ∈ x.1.T ∧ (x.1.G.rootEnds x.1.T x.1.r f).2 =
      (x.1.G.rootEnds x.1.T x.1.r x.2).1 ∧ ∃ P ∈ x.1.U, x.2 ∈ P ∧ f ∈ P)
    ((tableEdgeSize (a := Sigma.fst) parts.right).pair parts) repeatedBackupEntry).castOutput fun _ =>
      congrArg (fun b : Bool => [b]) (decide_eq_decide.mpr Iff.rfl)

end BoundedWeights.ThinInput
