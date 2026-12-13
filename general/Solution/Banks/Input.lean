module

public import Solution.Machines.FamilyEncoding
public import Solution.Machines.QueryFields
import Solution.Graph.ComponentEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.CountedWords
import Solution.Machines.Determinism
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.GuidePrefix
import Solution.Machines.UnaryLookups
import Solution.Optimization.VectorArithmetic
import Mathlib.Tactic

/-! Parse the bank input and retain its physical masks and component table. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure Input where
  G : Graph
  ratio : ℚ
  x : Guide G
  F : Edges G
  X : Edges G
  R : Edges G
  C : Shore G
  U : Finset (Shore G)
  pos : 0 < G.n

private def Input.tail (a : Input) : Word :=
  setWord a.F ++ (setWord a.X ++ (setWord a.R ++ (setWord a.C ++ familyWord a.U)))

private def Input.body (a : Input) : Word := graphWord a.G ++ (guideWord a.x ++ a.tail)

private def Input.word (a : Input) : Word := ratWord a.ratio ++ a.body

private def Input.parsed (a : Input) : Word :=
  frameWord (graphWord a.G) (frameWord (vectorWord a.x) (frameWord (ratWord a.ratio)
    (frameWord (setWord a.F) (frameWord (setWord a.X) (frameWord (setWord a.R) (frameWord (setWord a.C) (familyWord a.U)))))))

private def readBody : WordQuery Input.word Input.body :=
  (WordQuery.id Input.word).mapOutput Machine.dropRatWord (fun a => Machine.runs_dropRatWord a.ratio a.body)

private def readRatio : WordQuery Input.word (fun a => ratWord a.ratio) :=
  (WordQuery.id Input.word).mapOutput Machine.readRatWord (fun a => Machine.runs_readRatWord a.ratio a.body)

private def readGraph : WordQuery Input.word (fun a => graphWord a.G) :=
  readBody.mapOutput Machine.graphPrefix (fun a => Machine.runs_graphPrefix a.G _)

private def readGuide : WordQuery Input.word (fun a => vectorWord a.x) :=
  readBody.mapOutput Machine.graphGuide fun a => by
    simpa only [Input.body,guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using
      Machine.runs_graphGuide a.G a.x a.tail

private def readTail : WordQuery Input.word Input.tail :=
  readBody.mapOutput Machine.dropGraphGuide (fun a => Machine.runs_dropGraphGuide a.G a.x a.tail)

private def takeVertices : WordQuery Input.word (fun a => List.replicate a.G.n true) :=
  readGraph.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _

private def takeLabels : WordQuery Input.word (fun a => List.replicate a.G.m true) :=
  readGraph.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G []

private def frameMask {P : Input → ℕ} {S : (a : Input) → Finset (Fin (P a))} {tail : Input → Word}
    (width : WordQuery Input.word (fun a => List.replicate (P a) true))
    (raw : WordQuery Input.word (fun a => setWord (S a) ++ tail a)) :
    WordQuery Input.word (fun a => frameWord (setWord (S a)) (tail a)) :=
  (width.pair raw).mapOutput Machine.frameCountedPrefix fun a => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_frameCountedPrefix (setWord (S a)) (tail a)

private def parse : WordQuery Input.word Input.parsed :=
  let f := frameMask (S := Input.F) takeLabels readTail
  let x := frameMask (S := Input.X) takeLabels f.right
  let r := frameMask (S := Input.R) takeLabels x.right
  let c := frameMask (S := Input.C) takeVertices r.right
  readGraph.pair (readGuide.pair (readRatio.pair (f.left.pair (x.left.pair (r.left.pair c)))))

private def vertices : WordQuery Input.parsed (fun a => List.replicate a.G.n true) :=
  (WordQuery.id Input.parsed).left.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _

private def labels : WordQuery Input.parsed (fun a => List.replicate a.G.m true) :=
  (WordQuery.id Input.parsed).left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G []

private def componentsTable (a : Input) : Word :=
  wordBatch (List.ofFn fun v : V a.G => setWord (a.G.component a.F v))

private def componentMasks : WordQuery Input.parsed componentsTable :=
  let raw := WordQuery.id Input.parsed
  (raw.left.append raw.right.right.right.left).mapOutput Machine.markedComponentMasks (fun a =>
    Machine.runs_markedComponentMasks a.G a.F)

private def eligibleTable : WordQuery Input.parsed (fun a => wordBatch (familyMasks a.U)) :=
  let raw := WordQuery.id Input.parsed
  (vertices.pair raw.right.right.right.right.right.right.right).mapOutput Machine.frameFamily
    (fun a => Machine.runs_frameMaskFamily a.pos a.U)

private def eligibleShore : WordQuery Input.parsed (fun a => setWord (a.U.biUnion id)) :=
  (vertices.pair eligibleTable).mapOutput Machine.unionMasks fun a => by
    have hExists (w : Word) (hw : w ∈ familyMasks a.U) :
        ∃ v ∈ a.U, setWord v = w := (mem_familyMasks a.U w).mp hw
    let decode (w : Word) : Shore a.G :=
      if h : w ∈ familyMasks a.U then (hExists w h).choose else ∅
    let xs := (familyMasks a.U).map decode
    have hEnc : xs.map setWord = familyMasks a.U := by
      rw [List.map_map]
      have h := List.map_congr_left (l := familyMasks a.U) (g := id)
        (fun w hw => show (setWord ∘ decode) w = id w from by
          simpa only [Function.comp_def,id_eq,decode,hw,dite_true] using (hExists w hw).choose_spec.2)
      exact h.trans (List.map_id _)
    have hSet : xs.toFinset = a.U := by
      ext S
      simp only [List.mem_toFinset,xs,List.mem_map]
      constructor
      · rintro ⟨w,hw,rfl⟩
        simpa [decode,hw] using (hExists w hw).choose_spec.1
      · intro h
        have hw : setWord S ∈ familyMasks a.U := (mem_familyMasks _ _).mpr ⟨S,h,rfl⟩
        refine ⟨setWord S,hw,?_⟩
        apply setWord_injective
        simpa [decode,hw] using (hExists _ hw).choose_spec.2
    simpa only [hEnc,hSet] using Machine.runs_unionMasks xs

end WeightedECSS.Bank
