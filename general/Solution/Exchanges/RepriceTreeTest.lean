module

public import Solution.Exchanges.EnlargedTree
public import Solution.Exchanges.LiftedPriceEncoding
public import Solution.Exchanges.RepriceAnswer
public import Solution.Exchanges.TerminalBounds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphValues
import Solution.Parameters
import Mathlib.Tactic

/-! On the enlarged tree, either run the cheap test or return lifted prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private structure ScanTreeInput where
  a : PackingInput
  extra : Edges a.G
  T : Edges a.G

private def ScanTreeInput.word (x : ScanTreeInput) : Word := scannedTreeWord x.a x.extra x.T

private def treePrice : WordQuery ScanTreeInput.word (fun x => ratWord (x.a.G.price x.T)) :=
  let raw := WordQuery.id ScanTreeInput.word
  let prices : WordQuery ScanTreeInput.word (fun x => vectorWord x.a.G.c) :=
    raw.left.mapOutput Machine.graphPriceVector (fun x => Machine.runs_graphPriceVector x.a.G _)
  raw.right.right.sumOn prices

private def treeHigh (h : ℚ) : WordQuery ScanTreeInput.word (fun x => [decide
    ((1-h)*rationalSpend x.a.G x.a.g < x.a.G.price x.T)]) :=
  let spend := (WordQuery.id ScanTreeInput.word).left.pipe (PackingInput.spend.reindex ScanTreeInput.a)
  ((WordQuery.const ScanTreeInput.word (ratWord (1-h))).mulRat spend).lessRat treePrice

private def buyFromScans (h : ℚ) : Machine :=
  let a := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let extra := rest.compose Machine.keepFrameContext
  let T := rest.compose Machine.takeFramePayload
  let input := a.concatOutput (extra.concatOutput (T.concatOutput (Machine.constantWord (ratWord h))))
  input.compose ((Machine.cheapTreeTest h).compose Machine.repriceTag)

private def raiseTreePrices : Machine :=
  let graph := Machine.keepFrameContext.compose PackingInput.graph.machine
  let tree := Machine.takeFramePayload.compose Machine.takeFramePayload
  (Machine.constantWord [true,true]).concatOutput ((graph.pairOutput tree).compose Machine.liftedPrices)

private def enlargedTreeAnswer (h : ℚ) : Machine := (treeHigh h).machine.chooseQuery raiseTreePrices (buyFromScans h)

private theorem smallA_le_half {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) : smallA h ≤ h/2 := by
  have hm : (1 : ℚ) ≤ mSteps h := by exact_mod_cast mSteps_pos hh hh'
  have hn := one_le_pow₀ (n := 2) hm
  have hh1 : h ≤ 1 := hh'.trans (by norm_num)
  have hc : h^2 ≤ 1 := pow_le_one₀ hh.le hh1
  unfold smallA
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hc),mul_nonneg hh.le (sub_nonneg.mpr hn),hh.le]

private theorem scan_cheap_budget (a : PackingInput) {h : ℚ} {w : Mix (Arcs a.G)}
    (hs : a.G.atStop h (realPoint a.g) a.r w a.D) {R : ℕ → Edges a.G} (hR : a.G.allScans h a.D w R) :
    a.G.arcPrice a.D + (a.G.price (a.G.extraLabels h R) : ℝ) ≤
      (2+(h : ℝ)^2/100)*a.G.z (realPoint a.g) := by
  have ha := smallA_pos hs.1 hs.2.1
  have ha' := smallA_le_half hs.1 hs.2.1
  have hε : epsilon h ≤ h^2/400 := by
    rw [epsilon_eq_square]
    have he := pow_le_pow_left₀ ha.le ha' 2
    nlinarith only [he]
  have hε' : (epsilon h : ℝ) ≤ (h : ℝ)^2/400 := by exact_mod_cast hε
  obtain ⟨_,_,hBound,hNext,hEnd⟩ := (scan_cost a.G h (realPoint a.g) a.r w a.D hs).2 R hR
  have hz := hs.2.2.1.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := hs
  have hArc : a.G.arcPrice a.D ≤ (2+(h : ℝ)^2/400)*a.G.z (realPoint a.g) :=
    hp.trans (mul_le_mul_of_nonneg_right (add_le_add_right hε' 2) hz.le)
  calc
    _ ≤ (2+(h : ℝ)^2/400)*a.G.z (realPoint a.g) + 7/1000*(h : ℝ)^2*a.G.z (realPoint a.g) :=
      add_le_add hArc (hBound.trans (hNext.trans hEnd.le))
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (h : ℝ)) hz.le]

set_option maxHeartbeats 650000 in
private theorem runs_enlargedTreeAnswer (a : PackingInput) (h : ℚ) (w : Mix (Arcs a.G))
    (hs : a.G.atStop h (realPoint a.g) a.r w a.D) (R : ℕ → Edges a.G) (hR : a.G.allScans h a.D w R)
    (T : Edges a.G) (hT : a.G.treeFor T) (hSub : T ⊆ a.G.proj a.D ∪ a.G.extraLabels h R)
    (hMin : ∀ S ⊆ a.G.proj a.D ∪ a.G.extraLabels h R, a.G.tree S → a.G.price T ≤ a.G.price S) :
    RepriceAnswer (enlargedTreeAnswer h) h a.G a.g (scannedTreeWord a (a.G.extraLabels h R) T) := by
  let G := a.G
  let x := realPoint a.g
  let z := G.z x
  let S := G.extraLabels h R
  let b : ScanTreeInput := ⟨a,S,T⟩
  let input := b.word
  have hRoot := Machine.runs_keepFrameContext a.word (frameWord (setWord S) (setWord T))
  have hTail := Machine.runs_takeFramePayload a.word (frameWord (setWord S) (setWord T))
  have hExtra := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_keepFrameContext (setWord S) (setWord T))
  have hTree := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_takeFramePayload (setWord S) (setWord T))
  have hb : (treeHigh h).machine.runs input [decide ((1-(h : ℝ))*z < (G.price T : ℝ))] := by
    have hc := (treeHigh h).runs b
    change (treeHigh h).machine.runs input [decide ((1-h)*rationalSpend G a.g < G.price T)] at hc
    have he : decide ((1-h)*rationalSpend G a.g < G.price T) = decide ((1-(h : ℝ))*z < (G.price T : ℝ)) := by
      apply decide_eq_decide.mpr
      rw [← Rat.cast_lt (K := ℝ)]
      simp only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,rationalSpend_cast,z,x]
    rwa [he] at hc
  by_cases ht : (1-(h : ℝ))*z < (G.price T : ℝ)
  · have hg := Machine.runs_compose _ _ _ _ _ hRoot (PackingInput.graph.runs a)
    have hd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hg hTree)
      (Machine.runs_liftedPrices G T)
    have hWord := Machine.runs_concatOutput _ _ input _ _ (Machine.runs_constantWord input [true,true]) hd
    refine Or.inr (Or.inr ⟨G.liftedPrices T,?_,G.liftedPrices_admissible hT,?_,G.liftedPrices_guide_bound hs hR hT hSub hMin ht⟩)
    · exact Machine.runs_chooseQuery _ _ _ hb (fun _ => hWord) (fun h => (of_decide_eq_false h ht).elim)
    · change (1-(h : ℝ))*z < G.mst (G.liftedPrices T)
      rw [G.liftedPrices_mst hT.1 a.r.pos]
      exact ht
  · have hA := smallA_le_half hs.1 hs.2.1
    have hu : smallA h ≤ h := hA.trans (by linarith only [hs.1])
    have hU : h ≤ 1/2 := hs.2.1.trans (by norm_num)
    have hE : (epsilon h : ℝ) ≤ (h : ℝ)^2/100 := by
      have he := pow_le_pow_left₀ (smallA_pos hs.1 hs.2.1).le hu 2
      have he' : epsilon h ≤ h^2/100 := by rw [epsilon_eq_square]; linarith only [he]
      exact_mod_cast he'
    have hRHS := scan_cheap_budget a hs hR
    have hSub' : T ⊆ G.proj a.D ∪ S ∪ G.free := hSub.trans subset_union_left
    have hTest := Machine.runs_cheapTreeTest h hs.1 hs.2.1 G a.g a.r a.D S T h hs.2.2.1 hs.2.2.2.2.1
      hT hSub' hu hU (le_of_not_gt ht) hRHS
    have hArgs := Machine.runs_concatOutput _ _ input _ _ hRoot (Machine.runs_concatOutput _ _ input _ _
      hExtra (Machine.runs_concatOutput _ _ input _ _ hTree (Machine.runs_constantWord input (ratWord h))))
    have hExec (v v' : Word) (hM : (Machine.cheapTreeTest h).runs
        (graphWord G ++ guideWord a.g ++ natWord a.r.val ++ G.arcsWord a.D ++ setWord S ++ setWord T ++ ratWord h) v)
        (hTag : Machine.repriceTag.runs v v') :
        (enlargedTreeAnswer h).runs input v' := by
      have hReq := Machine.runs_compose _ _ _ _ _ (by simpa only [PackingInput.word,PackingInput.tail,List.append_assoc,G] using hArgs)
        (Machine.runs_compose _ _ _ _ _ hM hTag)
      exact Machine.runs_chooseQuery _ _ _ hb (fun h => (ht (of_decide_eq_true h)).elim) (fun _ => hReq)
    rcases hTest with ⟨H,hM,hF,hC⟩ | ⟨v,hM,hv⟩
    · exact Or.inl ⟨H,hExec _ _ hM (Machine.runs_repriceTag_false _),hF,hC.trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hE 2) hs.2.2.1.2.2.2.2.le)⟩
    · exact Or.inr (Or.inl ⟨v,hExec _ _ hM (Machine.runs_repriceTag_true _),hv⟩)

def Machine.repriceAfterSearch (h : ℚ) : Machine := (Machine.scannedTree h).compose (enlargedTreeAnswer h)

theorem Machine.runs_repriceAfterSearch (a : PackingInput) (h : ℚ) (w : Mix (Arcs a.G))
    (hs : a.G.atStop h (realPoint a.g) a.r w a.D) :
    RepriceAnswer (Machine.repriceAfterSearch h) h a.G a.g (frameWord a.word (wordBatch (w.map (moveItem a.G)))) := by
  obtain ⟨R,T,hR,hT,hSub,hMin,hRun⟩ := Machine.runs_scannedTree a h hs.1 w hs.2.2.1.2.1 hs.2.2.2.2.1
  exact RepriceAnswer.transport (fun _ h => Machine.runs_compose _ _ _ _ _ hRun h)
    (runs_enlargedTreeAnswer a h w hs R hR T hT hSub hMin)

end WeightedECSS
