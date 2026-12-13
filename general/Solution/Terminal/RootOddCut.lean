module

public import Solution.Terminal.RootEncoding
import all Solution.Terminal.RootEncoding
import all Solution.Terminal.RootGadget
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionRows
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Slack.InputParsing
import all Solution.Optimization.ExactLP.Machines.Composition
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Solution.Machines.FiniteLookup
import Solution.Machines.QueryFields
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Separate an odd shore with its error charges included in the cut. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def rootOrient (Q : Graph) (U : Finset (Fin (Q.n+2))) : Finset (Fin (Q.n+2)) :=
  if Q.errorRoot ∈ U then Uᶜ else U

private theorem root_orient_valid (Q : Graph) (w : Guide Q) (err : V Q → ℚ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ v, 0 ≤ err v) (heven : Even Q.n) (U : Finset (Fin (Q.n+2)))
    (hOdd : Odd U.card) (hCut : ExactLP.matchingCutMass Q.rootGadgetEnds (Q.rootGadgetWeight w err) U < 1) :
    let S := Q.rootShoreProject (rootOrient Q U)
    Odd S.card ∧ Q.matchMass w (Q.cut univ S) + (∑ v ∈ S, err v) < 1 := by
  let V := rootOrient Q U
  have hm := Q.root_mate_inside_iff w err hw he U hCut
  have hR : Q.errorRoot ∉ V := by
    by_cases h : Q.errorRoot ∈ U <;> simp [V,rootOrient,h]
  have hM : Q.errorRootMate ∉ V := by
    by_cases h : Q.errorRoot ∈ U
    · simp [V,rootOrient,h,hm.mp h]
    · simpa only [V,rootOrient,h,ite_false] using fun hh => h (hm.mpr hh)
  have hCard := congrArg Finset.card (Q.root_shore_eq V hR hM)
  rw [card_map] at hCard
  have hOddV : Odd V.card := by
    by_cases h : Q.errorRoot ∈ U
    · simp only [V,rootOrient,h,ite_true,card_compl,Fintype.card_fin]
      obtain ⟨k,hk⟩ := hOdd
      obtain ⟨l,hl⟩ := Q.root_vertices_even heven
      have hh := card_le_univ U
      rw [Fintype.card_fin] at hh
      refine ⟨l-k-1,?_⟩
      omega
    · simpa only [V,rootOrient,h,ite_false] using hOdd
  have hCutV : ExactLP.matchingCutMass Q.rootGadgetEnds (Q.rootGadgetWeight w err) V < 1 := by
    by_cases h : Q.errorRoot ∈ U
    · simpa only [V,rootOrient,h,ite_true,ExactLP.matchingCutMass,Q.root_complement_cut] using hCut
    · simpa only [V,rootOrient,h,ite_false] using hCut
  rw [Q.root_cut_value w err V hR hM] at hCutV
  exact ⟨hCard ▸ hOddV,hCutV⟩

private theorem root_extended_shore (Q : Graph) (S : Shore Q) :
    Q.rootShoreProject (S.map Q.errorVertex) = S := by
  ext v
  rw [rootShoreProject_mem]
  exact ⟨fun h => by
    obtain ⟨e,he,heq⟩ := mem_map.mp h
    exact Q.errorVertex.injective heq ▸ he,fun h => mem_map.mpr ⟨v,h,rfl⟩⟩

private theorem root_extended_absent (Q : Graph) (S : Shore Q) (b : Fin 2) :
    b.natAdd Q.n ∉ S.map Q.errorVertex := by
  intro h
  obtain ⟨v,_,he⟩ := mem_map.mp h
  have hh : v.val = Q.n+b.val := congrArg Fin.val he
  have hv := v.isLt
  omega

private theorem root_all_cuts (Q : Graph) (w : Guide Q) (err : V Q → ℚ)
    (h : ∀ U : Finset (Fin (Q.n+2)), Odd U.card → 1 ≤ ExactLP.matchingCutMass Q.rootGadgetEnds (Q.rootGadgetWeight w err) U) :
    ∀ S : Shore Q, Odd S.card → 1 ≤ Q.matchMass w (Q.cut univ S) + (∑ v ∈ S, err v) := by
  intro S hs
  have he := h (S.map Q.errorVertex) (by rwa [card_map])
  rw [Q.root_cut_value w err _ (root_extended_absent Q S 0) (root_extended_absent Q S 1),root_extended_shore] at he
  exact he

private structure RootMaskInput where
  a : RootInput
  U : Finset (Fin (a.graph.n+2))

private def RootMaskInput.word (b : RootMaskInput) : Word :=
  frameWord (List.replicate b.a.graph.n true) (setWord b.U)

private def invertMask : Machine := Machine.mapWord (fun b => [!b]) []

private theorem runs_invertMask {n : ℕ} (U : Finset (Fin n)) :
    invertMask.runs (setWord U) (setWord Uᶜ) := by
  have h := Machine.runs_mapWord (fun b => [!b]) [] (setWord U)
  simp only [List.append_nil,← List.map_eq_flatMap,setWord,List.map_ofFn,Function.comp_def] at h ⊢
  have he (v : Fin n) : (!decide (v ∈ U)) = decide (v ∈ Uᶜ) := by
    simp
  simpa only [he,invertMask] using h

private theorem rootMask_prefix (Q : Graph) (U : Finset (Fin (Q.n+2))) :
    setWord U = setWord (Q.rootShoreProject U) ++
      [decide (Q.errorRoot ∈ U),decide (Q.errorRootMate ∈ U)] := by
  have he : (fun i : Fin (Q.n+2) => decide (i ∈ U)) =
      Fin.append (fun i : V Q => decide (Q.errorVertex i ∈ U))
        (fun j : Fin 2 => decide (j.natAdd Q.n ∈ U)) := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro v
      rw [Fin.append_left]
      rfl
    · intro v
      rw [Fin.append_right]
  simp only [setWord,he,List.ofFn_fin_append,rootShoreProject_mem]
  rfl

private def orientAndProject : WordQuery RootMaskInput.word
    (fun b => setWord (b.a.graph.rootShoreProject (rootOrient b.a.graph b.U))) :=
  let raw := WordQuery.id RootMaskInput.word
  let atRoot : WordQuery RootMaskInput.word (fun b => List.replicate b.a.graph.errorRoot.val true) :=
    raw.left.castOutput fun _ => rfl
  let flag := atRoot.maskBit raw.right
  let flipped := raw.right.mapOutput invertMask (fun b => runs_invertMask b.U)
  let orient := (flag.choose flipped raw.right).castOutput
    (right := fun b => setWord (rootOrient b.a.graph b.U)) (fun b => by
      by_cases h : b.a.graph.errorRoot ∈ b.U <;> simp [rootOrient,h])
  (raw.left.pair orient).mapOutput Machine.takeCountedPrefix fun b => by
    have h := Machine.runs_takeCountedPrefix (setWord (b.a.graph.rootShoreProject (rootOrient b.a.graph b.U)))
      [decide (b.a.graph.errorRoot ∈ rootOrient b.a.graph b.U),decide (b.a.graph.errorRootMate ∈ rootOrient b.a.graph b.U)]
    simp only [setWord,List.length_ofFn] at h
    rw [rootMask_prefix]
    exact h

private def decodeRootShore : Machine :=
  ExactLP.dropHeadMachine.toMachine.compose ExactLP.gadgetMaskBitsMachine.toMachine

private theorem runs_decodeRootShore (a : RootInput) (U : Finset (Fin (a.graph.n+2))) :
    decodeRootShore.runs (true :: ExactLP.ordinaryBlockMaskWord (a.graph.rootGadgetInstance a.loopless) U) (setWord U) := by
  let G := a.graph.rootGadgetInstance a.loopless
  exact Machine.runs_compose _ _ _ _ _
    (ExactLP.dropHeadMachine.runs_toMachine (ExactLP.drop_head_machine_computes (true :: ExactLP.ordinaryBlockMaskWord G U)))
    (ExactLP.gadgetMaskBitsMachine.runs_toMachine (ExactLP.matching_ordinary_mask_bits_machine_computes G U))

private def rootOddAnswer : Machine :=
  let reply := Machine.keepFrameContext
  let width := Machine.takeFramePayload
  let flag := reply.compose Machine.firstBit
  let mask := (width.pairOutput (reply.compose decodeRootShore)).compose orientAndProject.machine
  flag.chooseQuery ((Machine.constantWord [true]).concatOutput mask) (Machine.constantWord [false])

private def rootOddCut : Machine :=
  let report := rootEncode.machine.compose ExactLP.matchingOddCutSearchMachine.toMachine
  (report.pairOutput rootInputVertices.machine).compose rootOddAnswer

set_option maxHeartbeats 1300000 in
private theorem runs_rootOddCut (a : RootInput) (heven : Even a.graph.n) (hw : ∀ e, 0 ≤ a.weight e)
    (he : ∀ v, 0 ≤ a.err v) :
    ((∀ S : Shore a.graph, Odd S.card → 1 ≤ a.graph.matchMass a.weight (a.graph.cut univ S) + ∑ v ∈ S, a.err v) ∧
      rootOddCut.runs a.word [false]) ∨
    ∃ S : Shore a.graph, Odd S.card ∧ a.graph.matchMass a.weight (a.graph.cut univ S) + (∑ v ∈ S, a.err v) < 1 ∧
      rootOddCut.runs a.word (true :: setWord S) := by
  let Q := a.graph
  let G := Q.rootGadgetInstance a.loopless
  let encoded := Q.rootGadgetWeight a.weight a.err
  have hN : 2 ≤ Q.n+2 := by omega
  have hEven := Q.root_vertices_even heven
  have hNN := Q.root_gadget_nonneg a.weight a.err hw he
  rcases ExactLP.matching_odd_cut_search_machine_computes hN hEven Q.rootGadgetEnds (Q.root_gadget_loopless a.loopless)
      encoded hNN with good | ⟨U,hOdd,hCut,hRun⟩
  · have hReport := Machine.runs_compose _ _ _ _ _ (rootEncode.runs a)
      (ExactLP.matchingOddCutSearchMachine.runs_toMachine good.2)
    let width := List.replicate Q.n true
    let s := frameWord [false] width
    have hPrep := Machine.runs_pairOutput _ _ a.word _ _ hReport (rootInputVertices.runs a)
    have hTest := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext [false] width) (Machine.runs_firstBit false [])
    exact Or.inl ⟨root_all_cuts Q a.weight a.err good.1,
      Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_chooseQuery _ _ _ hTest (by simp)
        (fun _ => Machine.runs_constantWord s [false]))⟩
  · let S := Q.rootShoreProject (rootOrient Q U)
    obtain ⟨hOddS,hCutS⟩ := root_orient_valid Q a.weight a.err hw he heven U hOdd hCut
    let msg := true :: ExactLP.ordinaryBlockMaskWord G U
    let width := List.replicate Q.n true
    let s := frameWord msg width
    have hReport := Machine.runs_compose _ _ _ _ _ (rootEncode.runs a)
      (ExactLP.matchingOddCutSearchMachine.runs_toMachine hRun)
    have hPrep := Machine.runs_pairOutput _ _ a.word _ _ hReport (rootInputVertices.runs a)
    have hMsg := Machine.runs_keepFrameContext msg width
    have hWidth := Machine.runs_takeFramePayload msg width
    have hTest := Machine.runs_compose _ _ _ _ _ hMsg (Machine.runs_firstBit true _)
    have hMask := Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ s _ _ hWidth (Machine.runs_compose _ _ _ _ _ hMsg (runs_decodeRootShore a U)))
      (orientAndProject.runs ⟨a,U⟩)
    have hOut := Machine.runs_concatOutput _ _ s _ _ (Machine.runs_constantWord s [true]) hMask
    exact Or.inr ⟨S,hOddS,hCutS,Machine.runs_compose _ _ _ _ _ hPrep
      (Machine.runs_chooseQuery _ _ _ hTest (fun _ => hOut) (by simp))⟩

end WeightedECSS
