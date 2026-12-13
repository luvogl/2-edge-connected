module

public import Solution.Exchanges.MoveFaceEncoding
public import Solution.Optimization.RationalQueries
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FlagCounts
import Solution.Machines.FrameFields
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.MaskRanks
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Read the move endpoints and compute their difference size. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

structure MoveInput where
  G : Graph
  r : V G
  D : Arcs G
  Y : Arcs G

@[expose] def MoveInput.word (s : MoveInput) : Word :=
  graphWord s.G ++ natWord s.r.val ++ s.G.arcsWord s.D ++ s.G.arcsWord s.Y

@[expose] def MoveInput.fields (s : MoveInput) : List Word :=
  [graphWord s.G,natWord s.r.val,s.G.arcsWord s.D,s.G.arcsWord s.Y]

@[expose] def MoveInput.framed (s : MoveInput) : Word := frameFields s.fields []

theorem arcsWord_width (G : Graph) (D : Arcs G) : (G.arcsWord D).length = G.m+G.m := by
  rw [arcsWord_ofFn,List.length_ofFn]

private def readMoves : Machine :=
  let arcCount := Machine.edgeCount.compose (Machine.unaryLengthAffine 2 0)
  let afterRoot := Machine.dropGraph.compose Machine.dropNatWord
  let masks := (arcCount.pairOutput afterRoot).compose Machine.frameCountedPrefix
  let D := masks.compose Machine.keepFrameContext
  let Y := masks.compose Machine.takeFramePayload
  let root := Machine.dropGraph.compose Machine.readNatWord
  Machine.graphPrefix.pairOutput (root.pairOutput (D.pairOutput (Y.compose Machine.frameEntry)))

def MoveInput.read : WordQuery MoveInput.word MoveInput.framed where
  machine := readMoves
  runs s := by
    let G := s.G
    let t := G.arcsWord s.D ++ G.arcsWord s.Y
    let suffix := natWord s.r.val ++ t
    let w := graphWord G ++ suffix
    have hg := Machine.runs_graphPrefix G suffix
    have hd := Machine.runs_dropGraph G suffix
    have hr := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_readNatWord s.r.val t)
    have hTail := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_dropNatWord s.r.val t)
    have hWidth := Machine.runs_unaryLengthAffine 2 0 (List.replicate G.m true)
    simp only [List.length_replicate,Nat.mul_two,Nat.add_zero] at hWidth
    have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_edgeCount G suffix) hWidth
    have hMasks := Machine.runs_frameCountedPrefix (G.arcsWord s.D) (G.arcsWord s.Y)
    rw [arcsWord_width] at hMasks
    have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hc hTail) hMasks
    have hD := Machine.runs_compose _ _ _ _ _ h (Machine.runs_keepFrameContext (G.arcsWord s.D) (G.arcsWord s.Y))
    have hY := Machine.runs_compose _ _ _ _ _ h (Machine.runs_takeFramePayload (G.arcsWord s.D) (G.arcsWord s.Y))
    have hEnd := Machine.runs_compose _ _ _ _ _ hY (Machine.runs_frameEntry (G.arcsWord s.Y))
    have hOut := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hr
      (Machine.runs_pairOutput _ _ w _ _ hD hEnd))
    simpa only [readMoves,w,suffix,t,G,MoveInput.word,MoveInput.framed,MoveInput.fields,
      frameFields,List.foldr_cons,List.foldr_nil,frameWord,List.append_nil,List.append_assoc,List.singleton_append] using hOut

def MoveInput.field (i : ℕ) (hi : i < 4) :
    WordQuery MoveInput.framed (fun s => s.fields[i]'(by simpa only [fields,List.length_cons,List.length_nil] using hi)) where
  machine := Machine.frameField i
  runs s := Machine.runs_frameField s.fields [] i _

def MoveInput.graphQuery : WordQuery MoveInput.framed (fun s => graphWord s.G) := field 0 (by decide)
def MoveInput.rootQuery : WordQuery MoveInput.framed (fun s => natWord s.r.val) := field 1 (by decide)
def MoveInput.baseQuery : WordQuery MoveInput.framed (fun s => s.G.arcsWord s.D) := field 2 (by decide)
def MoveInput.targetQuery : WordQuery MoveInput.framed (fun s => s.G.arcsWord s.Y) := field 3 (by decide)

def MoveInput.countQuery : WordQuery MoveInput.framed (fun s => List.replicate s.G.m true) :=
  graphQuery.mapOutput Machine.edgeCount fun s => by simpa only [List.append_nil] using Machine.runs_edgeCount s.G []

def MoveInput.widthQuery : WordQuery MoveInput.framed (fun s => List.replicate (s.G.m+s.G.m) true) :=
  countQuery.mapOutput (Machine.unaryLengthAffine 2 0) fun s => by
    simpa only [List.length_replicate,Nat.mul_two,Nat.add_zero] using
      Machine.runs_unaryLengthAffine 2 0 (List.replicate s.G.m true)

def MoveInput.networkQuery : WordQuery MoveInput.framed (fun s => (s.G.packingNetwork s.r).word) :=
  let allowed : WordQuery MoveInput.framed (fun s => setWord (univ : Edges s.G)) :=
    countQuery.castOutput fun s => by simp [setWord]
  let paid : WordQuery MoveInput.framed (fun s => setWord (∅ : Edges s.G)) :=
    countQuery.mapOutput (Machine.mapWord (fun _ => [false]) []) fun s => by
      have h := Machine.runs_mapWord (fun _ => [false]) [] (List.replicate s.G.m true)
      simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,
        decide_false,List.ofFn_const] using h
  let net := (graphQuery.pair (allowed.pair paid)).mapOutput Machine.encodeBidirectedPurchase
    (fun s => Machine.runs_encodeBidirectedPurchase s.G (Nat.zero_lt_of_lt s.r.isLt) univ ∅)
  (rootQuery.pair net).mapOutput Machine.installRoot fun s =>
    Machine.runs_installRoot (s.G.bidirectedPurchase ⟨0,Nat.zero_lt_of_lt s.r.isLt⟩ univ ∅) s.r

private theorem arcsWord_count (G : Graph) (A : Arcs G) : (G.arcsWord A).countP id = A.card := by
  let B : Finset (Fin (G.m+G.m)) := univ.filter (fun a => G.bidirectedArc a ∈ A)
  have he : G.arcsWord A = setWord B := by
    rw [arcsWord_ofFn]
    congr 1
    funext a
    apply decide_eq_decide.mpr
    simp [B]
  rw [he,setWord_countP]
  have hMap : B.map G.bidirectedArc.toEmbedding = A := by
    ext a
    constructor
    · simp [B]
    · intro ha
      exact mem_map.mpr ⟨G.bidirectedArc.symm a,by simp [B,ha],by simp⟩
  rw [← hMap,Finset.card_map]

private theorem arcsWord_diff (G : Graph) (D Y : Arcs G) :
    List.zipWith (fun y d : Bool => y && !d) (G.arcsWord Y) (G.arcsWord D) = G.arcsWord (Y \ D) := by
  simp only [arcsWord_ofFn,List.ofFn_eq_map,List.zipWith_map,List.zipWith_self]
  apply List.map_congr_left
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,Finset.mem_sdiff]

def Machine.moveSize : Machine := (Machine.zipMasks (fun y d : Bool => y && !d)).compose Machine.countFlags

theorem Machine.runs_moveSize (G : Graph) (D Y : Arcs G) :
    Machine.moveSize.runs (frameWord (G.arcsWord Y) (G.arcsWord D)) (natWord (G.moveSize D Y)) := by
  have h := Machine.runs_zipMasks (fun y d : Bool => y && !d) (G.arcsWord Y) (G.arcsWord D)
    (by rw [arcsWord_width,arcsWord_width])
  rw [arcsWord_diff] at h
  have h' := Machine.runs_countFlags (G.arcsWord (Y \ D))
  rw [arcsWord_count] at h'
  exact Machine.runs_compose _ _ _ _ _ h h'

def MoveInput.sizeQuery : WordQuery MoveInput.framed (fun s => natWord (s.G.moveSize s.D s.Y)) :=
  (targetQuery.pair baseQuery).mapOutput Machine.moveSize fun s => Machine.runs_moveSize s.G s.D s.Y

end WeightedECSS
