module

public import Solution.Ascending.MergerWorkingData
public import Solution.Machines.QueryFields
import Solution.Ascending.ResetInput
import Solution.Machines.BinaryFields
import Solution.Machines.CountedWords
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GuidePrefix
import Solution.Machines.TrimSuffix
import Solution.Terminal.Records
import Mathlib.Tactic

/-! Parse the graph, rational guides, grid and trace supplied to a large merger. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

private structure WireInput where
  c : Merger
  guide : Guide c.G
  realGuide : c.a.x = realPoint guide

private def WireInput.tail (a : WireInput) : Word := setWord a.c.C ++ a.c.a.traceWord a.c.t a.c.i

private def WireInput.band (a : WireInput) : Word := natWord a.c.i ++ a.tail

private def WireInput.grid (a : WireInput) : Word := a.c.a.p.word ++ a.band

private def WireInput.price (a : WireInput) : Word := guideWord a.c.a.d ++ a.grid

private def WireInput.body (a : WireInput) : Word := guideWord a.guide ++ a.price

private def WireInput.word (a : WireInput) : Word := graphWord a.c.G ++ a.body

private def WireInput.parsed (a : WireInput) : Word :=
  frameWord (graphWord a.c.G) (frameWord (guideWord a.guide) (frameWord (guideWord a.c.a.d)
    (frameWord (frameWord (List.replicate a.c.a.p.count true) (ratWord (a.c.a.p.top 0)))
      (frameWord (List.replicate a.c.i true) (frameWord (setWord a.c.C) (a.c.a.traceWord a.c.t a.c.i))))))

private def parseGraph : WordQuery WireInput.word (fun a => graphWord a.c.G) :=
  (WordQuery.id WireInput.word).mapOutput Machine.graphPrefix fun a => Machine.runs_graphPrefix a.c.G a.body

private def parseGuide : WordQuery WireInput.word (fun a => guideWord a.guide) :=
  (WordQuery.id WireInput.word).mapOutput Machine.graphGuide fun a => Machine.runs_graphGuide a.c.G a.guide a.price

private def priceSuffix : WordQuery WireInput.word (fun a => graphWord a.c.G ++ a.price) :=
  parseGraph.append ((WordQuery.id WireInput.word).mapOutput Machine.dropGraphGuide fun a =>
    Machine.runs_dropGraphGuide a.c.G a.guide a.price)

private def parsePrice : WordQuery WireInput.word (fun a => guideWord a.c.a.d) :=
  priceSuffix.mapOutput Machine.graphGuide fun a => Machine.runs_graphGuide a.c.G a.c.a.d a.grid

private def parseGridSuffix : WordQuery WireInput.word WireInput.grid :=
  priceSuffix.mapOutput Machine.dropGraphGuide fun a => Machine.runs_dropGraphGuide a.c.G a.c.a.d a.grid

private def parseBand : WordQuery WireInput.word WireInput.band :=
  let first : WordQuery WireInput.word (fun a => ratWord (a.c.a.p.first : ℚ) ++ (natWord a.c.a.p.count ++ a.band)) :=
    parseGridSuffix.mapOutput Machine.dropRatWord fun a => by
      simpa only [WireInput.grid,Grid.word,List.append_assoc] using
        Machine.runs_dropRatWord a.c.a.p.phase (ratWord (a.c.a.p.first : ℚ) ++ (natWord a.c.a.p.count ++ a.band))
  let number := first.mapOutput Machine.dropRatWord (fun a => Machine.runs_dropRatWord (a.c.a.p.first : ℚ) _)
  number.mapOutput Machine.dropNatWord (fun a => Machine.runs_dropNatWord a.c.a.p.count a.band)

private def parseGrid : WordQuery WireInput.word (fun a => frameWord (List.replicate a.c.a.p.count true) (ratWord (a.c.a.p.top 0))) :=
  let gridWord := (parseBand.pair parseGridSuffix).mapOutput Machine.trimSuffix fun a =>
    Machine.runs_trimSuffix a.band a.c.a.p.word a.band rfl
  let packet := parseGraph.append (parseGuide.append (parsePrice.append gridWord))
  (packet.mapOutput Machine.readResetInput fun a => by
    simpa only [List.append_assoc] using Machine.runs_readResetInput a.c.G a.guide a.c.a.d a.c.a.p a.c.ready.1.2.1 a.c.ready.1.2.2).right.left

private theorem WireInput.band_count_lower (a : WireInput) : a.c.i ≤ a.tail.length := by
  let entry (i : ℕ) := setWord (a.c.t.bought i) ++ setWord (a.c.t.entry i) ++ familyWord (a.c.t.flags i) ++ familyWord (a.c.t.saving i)
  let record (i : ℕ) (C : Shore a.c.G) := setWord C ++ setWord (a.c.t.stored i C) ++ setWord (a.c.t.connectors i C)
  let band (i : ℕ) := entry i ++ listWord id (((a.c.a.parts (i+1)).val.map (record i)).sort (· ≤ ·))
  have hlen : ∀ i, 1 ≤ (band i).length := by
    intro i
    have hNat : ∀ n, 1 ≤ (natWord n).length := by intro n; simp only [natWord,List.length_append,List.length_cons]; omega
    have hB := hNat (((a.c.a.parts (i+1)).val.map (record i)).sort (· ≤ ·)).length
    unfold band listWord
    simp only [List.length_append]
    omega
  have he (xs : List ℕ) : xs.length ≤ (xs.flatMap band).length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have h := hlen i
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hN := he (List.range a.c.i)
  rw [List.length_range] at hN
  change a.c.i ≤ (setWord a.c.C ++ (natWord a.c.t.residue ++ listWord band (List.range a.c.i) ++ entry a.c.i)).length
  simp only [List.length_append,listWord] at *
  omega

private def parseIndex : WordQuery WireInput.word (fun a => List.replicate a.c.i true) :=
  parseBand.mapOutput Machine.listCount fun a => Machine.runs_listCount a.c.i a.tail a.band_count_lower

private def parseShoreTrace : WordQuery WireInput.word (fun a => frameWord (setWord a.c.C) (a.c.a.traceWord a.c.t a.c.i)) :=
  let n := parseGraph.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.c.G.n _
  let rest := parseBand.mapOutput Machine.dropNatWord (fun a => Machine.runs_dropNatWord a.c.i a.tail)
  (n.pair rest).mapOutput Machine.frameCountedPrefix fun a => by
    simpa only [WireInput.tail,setWord,List.length_ofFn] using
      Machine.runs_frameCountedPrefix (setWord a.c.C) (a.c.a.traceWord a.c.t a.c.i)

private def parseWire : WordQuery WireInput.word WireInput.parsed :=
  parseGraph.pair (parseGuide.pair (parsePrice.pair (parseGrid.pair (parseIndex.pair parseShoreTrace))))

end WeightedECSS.Graph.Climb.Merger
