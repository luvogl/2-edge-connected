module

public import Solution.Rounding.BoxQueries
public import Solution.Rounding.DiamondCutEncoding
public import Solution.Rounding.Oracle
import all Solution.Exchanges.SingleGuideReduction
import Solution.Graph.QueryOperations
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.GraphValues
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Query order for the objective search. The unit box and ordinary
cuts precede the strengthened rounding oracle. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph

structure ProbeAnswer (G : Graph) where
  normal : Guide G
  buy : Option (Edges G)

@[expose] def buyWord {G : Graph} (h : Option (Edges G)) : Word := h.elim [false] (fun H => true :: setWord H)

@[expose] def ProbeAnswer.word {G : Graph} (a : ProbeAnswer G) : Word :=
  frameWord (vectorWord a.normal) (buyWord a.buy)

@[expose] def ProbeAnswer.valid {G : Graph} (a : ProbeAnswer G) (assembly : Machine) (g : Guide G) : Prop :=
  match a.buy with
  | none => ∀ y,G.diamond assembly y → G.dot a.normal y < G.dot a.normal (realPoint g)
  | some H => a.normal = G.c ∧ G.feasible H ∧ (G.price H : ℝ) ≤ oracleFactor * G.z (realPoint g)

namespace GuideProbe

private def fields := WordQuery.id GuideProbe.word

private def width : WordQuery GuideProbe.word (fun a => List.replicate a.G.m true) :=
  fields.left.edgeTicks (G := GuideProbe.G)

private def prices : WordQuery GuideProbe.word (fun a => vectorWord a.G.c) :=
  fields.left.mapOutput Machine.graphPriceVector (fun a => by simpa using Machine.runs_graphPriceVector a.G [])

private def guideRequest : WordQuery GuideProbe.word (fun a => graphWord a.G ++ guideWord a.g) :=
  (fields.left.append fields.right.right).castOutput (fun a => by rw [guideWord_eq_vectorWord])

private def queryRounding (oracle : Machine) : Machine := guideRequest.machine.compose oracle

private def roundingPurchase (oracle : Machine) : Machine :=
  let bought := (Machine.constantWord [true]).concatOutput ((queryRounding oracle).compose Machine.dropBit)
  prices.machine.pairOutput bought

private def roundingCut (oracle : Machine) : Machine :=
  let read := guideRequest.machine.pairOutput ((queryRounding oracle).compose Machine.dropBit)
  (read.compose diamondCutNormal).pairOutput (Machine.constantWord [false])

private def queryDiamond (oracle : Machine) : Machine :=
  ((queryRounding oracle).compose Machine.firstBit).chooseQuery (roundingCut oracle) (roundingPurchase oracle)

private theorem runs_queryDiamond (oracle assembly : Machine)
    (hO : ∀ (G : Graph) (g : Guide G), G.context (realPoint g) →
      (∃ H, oracle.runs (graphWord G ++ guideWord g) (false :: setWord H) ∧ G.feasible H ∧
        (G.price H : ℝ) ≤ oracleFactor * G.z (realPoint g)) ∨
      ∃ w, oracle.runs (graphWord G ++ guideWord g) (true :: w) ∧ G.separatesDiamond assembly (realPoint g) w)
    (a : GuideProbe) (hCtx : a.G.context (realPoint a.g)) :
    ∃ r : ProbeAnswer a.G,(queryDiamond oracle).runs a.word r.word ∧ r.valid assembly a.g := by
  rcases hO a.G a.g hCtx with ⟨H,hr,hF,hCost⟩ | ⟨w,hr,hSep⟩
  · have hReply := Machine.runs_compose _ _ _ _ _ (guideRequest.runs a) hr
    have hTag := Machine.runs_compose _ _ _ _ _ hReply (Machine.runs_firstBit false (setWord H))
    have hMask := Machine.runs_compose _ _ _ _ _ hReply (Machine.runs_dropBit false (setWord H))
    have hBuy := Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord a.word [true]) hMask
    exact ⟨⟨a.G.c,some H⟩,Machine.runs_chooseQuery _ _ _ hTag (by simp) (fun _ =>
      Machine.runs_pairOutput _ _ _ _ _ (prices.runs a) hBuy),rfl,hF,hCost⟩
  · let arg : DiamondCutInput := ⟨a.G,a.g,w⟩
    obtain ⟨d,hCut,hd⟩ := diamond_cut_normal_runs assembly arg hCtx hSep
    have hReply := Machine.runs_compose _ _ _ _ _ (guideRequest.runs a) hr
    have hTag := Machine.runs_compose _ _ _ _ _ hReply (Machine.runs_firstBit true w)
    have hVal := Machine.runs_compose _ _ _ _ _ hReply (Machine.runs_dropBit true w)
    have hArg := Machine.runs_pairOutput _ _ _ _ _ (guideRequest.runs a) hVal
    have he := Machine.runs_compose _ _ _ _ _ hArg hCut
    exact ⟨⟨d,none⟩,Machine.runs_chooseQuery _ _ _ hTag (fun _ =>
      Machine.runs_pairOutput _ _ _ _ _ he (Machine.runs_constantWord a.word [false])) (by simp),hd⟩

private def probeCut : Machine := (fields.left.pair fields.right.right).machine.compose capacityCut

private abbrev ShoreInput := (a : GuideProbe) × Shore a.G

private def ordinaryInput (s : ShoreInput) : Word := frameWord s.1.word (setWord s.2)

private def ordinaryCut : WordQuery ordinaryInput (fun s => vectorWord (fun i => -s.1.G.unitMask (s.1.G.cut univ s.2) i)) :=
  let raw := WordQuery.id ordinaryInput
  let graph := raw.left.left
  let m := graph.edgeTicks (G := fun s : ShoreInput => s.1.G)
  negVectorQuery m (graph.cutMask m.univMask raw.right).maskIndicator

private def ordinaryReject : Machine :=
  let shore := probeCut.compose Machine.dropBit
  let normal := (Machine.identityWord.pairOutput shore).compose ordinaryCut.machine
  normal.pairOutput (Machine.constantWord [false])

private def queryCapacity (oracle : Machine) : Machine :=
  (probeCut.compose Machine.firstBit).chooseQuery ordinaryReject (queryDiamond oracle)

private theorem ordinary_reject_runs (a : GuideProbe) (S : Shore a.G) (hS : a.G.proper S)
    (hLow : a.G.mass (realPoint a.g) (a.G.cut univ S) < 2)
    (hCut : probeCut.runs a.word (true :: setWord S)) (assembly : Machine) :
    ∃ r : ProbeAnswer a.G,ordinaryReject.runs a.word r.word ∧ r.valid assembly a.g := by
  let d : Guide a.G := fun i => -a.G.unitMask (a.G.cut univ S) i
  have hS' := Machine.runs_compose _ _ _ _ _ hCut (Machine.runs_dropBit true (setWord S))
  have hs := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord a.word) hS'
  have hn := Machine.runs_compose _ _ _ _ _ hs (ordinaryCut.runs ⟨a,S⟩)
  refine ⟨⟨d,none⟩,Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_constantWord a.word [false]),?_⟩
  intro y hy
  have hh := hy.1.1.2 S hS
  simp only [d,dot_neg,Graph.dot_unitMask,neg_lt_neg_iff]
  exact hLow.trans_le hh

private def rejectBox : Machine :=
  (boxTestMachine.compose Machine.dropBit).pairOutput (Machine.constantWord [false])

def query (oracle : Machine) : Machine :=
  (boxTestMachine.compose Machine.firstBit).chooseQuery rejectBox (queryCapacity oracle)

theorem query_runs (oracle assembly : Machine)
    (hO : ∀ (G : Graph) (g : Guide G), G.context (realPoint g) →
      (∃ H, oracle.runs (graphWord G ++ guideWord g) (false :: setWord H) ∧ G.feasible H ∧
        (G.price H : ℝ) ≤ oracleFactor * G.z (realPoint g)) ∨
      ∃ w, oracle.runs (graphWord G ++ guideWord g) (true :: w) ∧ G.separatesDiamond assembly (realPoint g) w)
    (a : GuideProbe) (hn : 2 ≤ a.G.n) (hN : a.G.normal) (hf : a.G.feasible univ) (hFree : ¬ a.G.feasible a.G.free)
    (hFix : ∀ e ∈ a.G.free,a.g e = 1) :
    ∃ r : ProbeAnswer a.G,(query oracle).runs a.word r.word ∧ r.valid assembly a.g := by
  rcases box_test_runs a with ⟨hr,hBox⟩ | ⟨d,hr,hSep⟩
  · have hTag := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit false [])
    have hNN (e : E a.G) : 0 ≤ a.g e := by
      exact Rat.cast_nonneg.mp (hBox e).1
    let x : CapacityInput := ⟨a.G,a.g,hNN⟩
    have hTest (w : Word) (hw : capacityCut.runs x.word w) : probeCut.runs a.word w :=
      Machine.runs_compose _ _ _ _ _ ((fields.left.pair fields.right.right).runs a) hw
    have emit (r : ProbeAnswer a.G) (hr : (queryCapacity oracle).runs a.word r.word) :
        (query oracle).runs a.word r.word :=
      Machine.runs_chooseQuery _ _ _ hTag (by simp) (fun _ => hr)
    rcases capacity_cut_runs x with ⟨hr,hCap⟩ | ⟨S,hS,hBad,hr⟩
    · have hOrd : a.G.ordinary (realPoint a.g) := ⟨⟨hBox,hCap⟩,fun e he => by simp [realPoint,hFix e he]⟩
      have hZ := lt_of_le_of_ne (a.G.z_nonneg_of_boxed hOrd.1)
        (fun h => hFree (free_feasible_at_zero a.G hOrd h.symm))
      obtain ⟨res,hr',hValid⟩ := runs_queryDiamond oracle assembly hO a ⟨hn,hN,hf,hOrd,hZ⟩
      have hTest' := Machine.runs_compose _ _ _ _ _ (hTest _ hr) (Machine.runs_firstBit false [])
      exact ⟨res,emit res (Machine.runs_chooseQuery _ _ _ hTest' (by simp) (fun _ => hr')),hValid⟩
    · obtain ⟨res,hr',hValid⟩ := ordinary_reject_runs a S hS hBad (hTest _ hr) assembly
      have hTest' := Machine.runs_compose _ _ _ _ _ (hTest _ hr) (Machine.runs_firstBit true (setWord S))
      exact ⟨res,emit res (Machine.runs_chooseQuery _ _ _ hTest' (fun _ => hr') (by simp)),hValid⟩
  · have hTag := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit true (vectorWord d))
    have hN := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_dropBit true (vectorWord d))
    exact ⟨⟨d,none⟩,Machine.runs_chooseQuery _ _ _ hTag (fun _ =>
      Machine.runs_pairOutput _ _ _ _ _ hN (Machine.runs_constantWord a.word [false])) (by simp),
        fun y hy => hSep y hy.1.1.1⟩

end GuideProbe
end WeightedECSS.Rounding
