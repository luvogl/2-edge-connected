module

public import Solution.ThinSets.CoverTreeCost
public import Solution.Machines.WordQueries
public import Solution.Graph.ArcEncoding
import Solution.Graph.PathEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.BoundedIndices
import Solution.Machines.CountedWords
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.UnaryLookups

/-! Read the graph, tree, root, and reference family from a thin-ratio request. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

structure ThinInput where
  G : Graph
  T : Edges G
  r : V G
  U : Finset (Edges G)
  tree : G.treeFor T
  reference : G.reference T r U

namespace ThinInput

@[expose] def referenceMasks (a : ThinInput) : List Word :=
  @Multiset.sort Word (a.U.val.map setWord) (· ≤ ·) (fun _ _ => Classical.propDecidable _)
    inferInstance inferInstance inferInstance

lemma referenceMasks_length (a : ThinInput) : a.referenceMasks.length = a.U.card := by
  rw [referenceMasks,Multiset.length_sort,Multiset.card_map,Finset.card_def]

lemma family_word_eq (a : ThinInput) : familyWord a.U = natWord a.U.card ++ a.referenceMasks.flatten := by
  change natWord a.referenceMasks.length ++ a.referenceMasks.flatMap id = _
  rw [a.referenceMasks_length,List.flatMap_def,List.map_id]

@[expose] def word (a : ThinInput) : Word := graphWord a.G ++ setWord a.T ++ natWord a.r.val ++ familyWord a.U

@[expose] def afterGraph (a : ThinInput) : Word := setWord a.T ++ (natWord a.r.val ++ familyWord a.U)

lemma word_eq (a : ThinInput) : a.word = graphWord a.G ++ a.afterGraph := by simp only [word,afterGraph,List.append_assoc]

def inputGraph : WordQuery word (fun a => graphWord a.G) :=
  ⟨Machine.graphPrefix, fun a => a.word_eq ▸ Machine.runs_graphPrefix a.G a.afterGraph⟩

def inputSize : WordQuery word (fun a => List.replicate a.G.n true) :=
  ⟨Machine.takeUnaryPrefix,fun a => by
    simpa only [word,graphWord,List.append_assoc,List.singleton_append,List.cons_append] using
      Machine.runs_takeUnaryPrefix a.G.n _⟩

def edgeSize : WordQuery word (fun a => List.replicate a.G.m true) :=
  ⟨Machine.edgeCount,fun a => a.word_eq ▸ Machine.runs_edgeCount a.G a.afterGraph⟩

def graphTail : WordQuery word afterGraph :=
  ⟨Machine.dropGraph,fun a => a.word_eq ▸ Machine.runs_dropGraph a.G a.afterGraph⟩

def splitTree : WordQuery word (fun a => frameWord (setWord a.T) (natWord a.r.val ++ familyWord a.U)) :=
  (edgeSize.pair graphTail).mapOutput Machine.frameCountedPrefix fun a => by
    simpa only [afterGraph,setWord,List.length_ofFn] using
      Machine.runs_frameCountedPrefix (setWord a.T) (natWord a.r.val ++ familyWord a.U)

def inputTree : WordQuery word (fun a => setWord a.T) := splitTree.left

def inputRoot : WordQuery word (fun a => List.replicate a.r.val true) :=
  let raw := splitTree.right.mapOutput Machine.readNatWord (fun a => Machine.runs_readNatWord a.r.val (familyWord a.U))
  let indexed := (raw.append inputGraph).mapOutput boundedBinaryIndexMachine fun a => by
    have hn : a.G.n ≤ (graphWord a.G).length := by
      simp only [graphWord,List.length_append,List.length_replicate,List.length_singleton]
      omega
    simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using
      Machine.runs_boundedBinaryIndex a.r.val (graphWord a.G) (a.r.isLt.le.trans hn)
  indexed.mapOutput Machine.takeUnaryPrefix fun a => Machine.runs_takeUnaryPrefix a.r.val (graphWord a.G)

def inputReference : WordQuery word (fun a => familyWord a.U) :=
  splitTree.right.mapOutput Machine.dropNatWord (fun a => Machine.runs_dropNatWord a.r.val (familyWord a.U))

def inputReferenceBody : WordQuery word (fun a => a.referenceMasks.flatten) :=
  inputReference.mapOutput Machine.dropNatWord (fun a => by
    rw [a.family_word_eq]
    exact Machine.runs_dropNatWord a.U.card a.referenceMasks.flatten)

def referenceSize : WordQuery word (fun a => List.replicate a.U.card true) :=
  let raw : WordQuery word (fun a => natWord a.U.card) := inputReference.mapOutput Machine.readNatWord (fun a => by
    rw [a.family_word_eq]
    exact Machine.runs_readNatWord a.U.card a.referenceMasks.flatten)
  let indexed := (raw.append inputGraph).mapOutput boundedBinaryIndexMachine fun a => by
    simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using
      Machine.runs_boundedBinaryIndex a.U.card (graphWord a.G)
        ((a.G.reference_card_le_edges a.reference).trans a.G.edgeCount_le_graphWord)
  indexed.mapOutput Machine.takeUnaryPrefix fun a => Machine.runs_takeUnaryPrefix a.U.card (graphWord a.G)

def rootPaths : WordQuery word (fun a => wordBatch (List.ofFn fun v : V a.G => setWord (a.G.path a.T a.r v))) :=
  (inputGraph.pair (inputRoot.pair inputTree)).mapOutput Machine.rootPathMasks
    (fun a => Machine.runs_rootPathMasks a.G a.tree.1 a.r)

def endpointTable : WordQuery word (fun a => wordBatch ((arcOrder a.G).map (endpointFrame a.G))) :=
  ⟨Machine.arcEndpointTable,fun a => a.word_eq ▸ Machine.runs_arcEndpointTable a.G a.afterGraph⟩

end ThinInput
end BoundedWeights
