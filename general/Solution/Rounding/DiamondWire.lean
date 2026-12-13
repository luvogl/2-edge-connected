module

public import Solution.Ascending.UpperEncoding
public import Solution.Rounding.CapacityQueries
import Solution.Machines.GuidePrefix
import Solution.Machines.GraphPrefix
import Solution.Machines.UnaryLookups
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read the priced part of a diamond witness. The same encoding yields
the terminal certificate or the upper-grid price vector. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS.Rounding
open Graph

private structure GridSuffix where
  p : Grid
  tail : Word

private def GridSuffix.word (a : GridSuffix) : Word := a.p.word ++ a.tail

private def splitGrid : WordQuery GridSuffix.word (fun a => frameWord a.p.word a.tail) :=
  let raw := WordQuery.id GridSuffix.word
  let expr := raw.mapOutput Machine.dropRatWord (fun a => by
    simpa only [GridSuffix.word,Grid.word,List.append_assoc] using
      Machine.runs_dropRatWord a.p.phase (ratWord (a.p.first : ℚ) ++ natWord a.p.count ++ a.tail))
  let count := expr.mapOutput Machine.dropRatWord (fun a => by
    simpa only [List.append_assoc] using Machine.runs_dropRatWord (a.p.first : ℚ) (natWord a.p.count ++ a.tail))
  let phase := raw.mapOutput Machine.readRatWord (fun a => by
    simpa only [GridSuffix.word,Grid.word,List.append_assoc] using
      Machine.runs_readRatWord a.p.phase (ratWord (a.p.first : ℚ) ++ natWord a.p.count ++ a.tail))
  let first := expr.mapOutput Machine.readRatWord (fun a => by
    simpa only [List.append_assoc] using Machine.runs_readRatWord (a.p.first : ℚ) (natWord a.p.count ++ a.tail))
  let c := count.mapOutput Machine.readNatWord (fun a => Machine.runs_readNatWord a.p.count a.tail)
  let t := count.mapOutput Machine.dropNatWord (fun a => Machine.runs_dropNatWord a.p.count a.tail)
  (phase.append (first.append c)).pair t |>.castOutput (fun a => by
    simp only [Grid.word,List.append_assoc])

structure PriceWitness where
  a : AscendingInput
  tail : Word

@[expose] def PriceWitness.word (s : PriceWitness) : Word := frameWord
  (graphWord s.a.G ++ guideWord s.a.g) (guideWord s.a.d ++ s.a.p.word ++ s.tail)

private def PriceWitness.priced (s : PriceWitness) : Word :=
  graphWord s.a.G ++ (guideWord s.a.d ++ (s.a.p.word ++ s.tail))

private def PriceWitness.atPrice : WordQuery PriceWitness.word PriceWitness.priced :=
  let raw := WordQuery.id PriceWitness.word
  let graph := raw.left.mapOutput Machine.graphPrefix (fun s => Machine.runs_graphPrefix s.a.G (guideWord s.a.g))
  (graph.append raw.right).castOutput (fun _ => by simp only [PriceWitness.priced,List.append_assoc])

private def PriceWitness.afterPrices : WordQuery PriceWitness.word (fun s => s.a.p.word ++ s.tail) :=
  atPrice.mapOutput Machine.dropGraphGuide (fun s => Machine.runs_dropGraphGuide s.a.G s.a.d (s.a.p.word ++ s.tail))

private def PriceWitness.gridFields : WordQuery PriceWitness.word (fun s => frameWord s.a.p.word s.tail) :=
  afterPrices.pipe (splitGrid.reindex (fun s : PriceWitness => ⟨s.a.p,s.tail⟩))

def PriceWitness.payload : WordQuery PriceWitness.word (fun s => s.tail) := gridFields.right

private def PriceWitness.ascending : WordQuery PriceWitness.word (fun s => s.a.word) :=
  let raw := WordQuery.id PriceWitness.word
  let d := atPrice.mapOutput Machine.graphGuide (fun s => Machine.runs_graphGuide s.a.G s.a.d (s.a.p.word ++ s.tail))
  (raw.left.append (d.append gridFields.left)).castOutput (fun _ => by
    simp only [PriceWitness.word,AscendingInput.word,List.append_assoc])

def PriceWitness.upper : WordQuery PriceWitness.word (fun s => vectorWord (s.a.G.upper s.a.d s.a.p)) :=
  (ascending.pipe (ascendingContext.reindex PriceWitness.a)).pipe (upperGuideQuery.reindex PriceWitness.a)
    |>.castOutput (fun s => guideWord_eq_vectorWord _)

end WeightedECSS.Rounding
