module

public import Solution.Frontier.CutThreshold
public import Solution.Frontier.LiftShoreMask
public import Solution.Frontier.SplitMass
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.RepriceEncoding
import Solution.Graph.ShoreEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BinaryFields
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.GraphValues
import Solution.Machines.SelectionQueries
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Detect a deficient cut on the induced graph of the surviving vertices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

private structure RestrictedInput where
  G : Graph
  C : Shore G
  bound : ℚ

private def RestrictedInput.word (d : RestrictedInput) : Word :=
  frameWord (graphWord d.G) (frameWord (setWord d.C) (ratWord d.bound))

private structure RestrictedNonempty extends RestrictedInput where
  pos : 0 < C.card

private def RestrictedNonempty.word (d : RestrictedNonempty) : Word := d.toRestrictedInput.word

private def RestrictedNonempty.labels (d : RestrictedNonempty) : Edges d.G := d.G.internal univ d.C

private def RestrictedNonempty.cap (d : RestrictedNonempty) (e : E d.G) : ℚ := if e ∈ d.labels then d.G.c e else 0

private lemma RestrictedNonempty.cap_nonneg (d : RestrictedNonempty) (e : E d.G) : 0 ≤ d.cap e := by
  unfold cap
  split
  · exact d.G.nonneg e
  · rfl

private abbrev RestrictedNonempty.shore (d : RestrictedNonempty) := d.G.shoreGraph d.C d.pos
private abbrev RestrictedNonempty.priced (d : RestrictedNonempty) := d.shore.reprice d.cap d.cap_nonneg

private def restrictedRequest : WordQuery RestrictedNonempty.word (fun d =>
    frameWord (graphWord d.priced) (ratWord d.bound)) :=
  let raw := WordQuery.id RestrictedNonempty.word
  let width := raw.left.edgeTicks (G := fun d : RestrictedNonempty => d.G)
  let selected := raw.left.internalMask (G := fun d : RestrictedNonempty => d.G) (B := fun _ => univ)
    width.univMask raw.right.left
  let prices : WordQuery RestrictedNonempty.word (fun d => vectorWord d.G.c) := raw.left.mapOutput Machine.graphPriceVector
    (fun d => by simpa only [List.append_nil] using Machine.runs_graphPriceVector d.G [])
  let caps : WordQuery RestrictedNonempty.word (fun d => vectorWord d.cap) := width.maskRatVector selected prices
  let shore := (raw.left.pair raw.right.left).mapOutput Machine.shoreGraphWord (fun d => Machine.runs_shoreGraphWord d.G d.C d.pos)
  let priced := (shore.pair caps).mapOutput Machine.repriceGraph (fun d => Machine.runs_repriceGraph d.shore d.cap d.cap_nonneg)
  priced.pair raw.right.right

private lemma linksBetween_internal_cut {G : Graph} {C S : Shore G} (hS : S ⊆ C) :
    G.cut (G.internal univ C) S = linksBetween G S (C \ S) := by
  ext e
  simp only [Graph.mem_cut_iff,internal,mem_filter,mem_univ,true_and,mem_linksBetween,mem_sdiff]
  have h₁ (h : (G.ends e).1 ∈ S) := hS h
  have h₂ (h : (G.ends e).2 ∈ S) := hS h
  tauto

private lemma lift_subset (d : RestrictedNonempty) (S : Shore d.shore) : d.G.liftShore d.C S ⊆ d.C := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv
  exact d.G.shoreVertex_mem d.C i

private lemma price_lifted (d : RestrictedNonempty) (S : Shore d.shore) :
    d.priced.price (d.priced.cut univ S) = d.G.price (linksBetween d.G (d.G.liftShore d.C S) (d.C \ d.G.liftShore d.C S)) := by
  have hCut : d.priced.cut univ S = d.shore.cut univ S := rfl
  rw [hCut]
  change (∑ e ∈ d.shore.cut univ S,d.cap e) = _
  unfold RestrictedNonempty.cap
  rw [← sum_filter]
  have he : (d.shore.cut univ S).filter (· ∈ d.labels) = d.shore.cut d.labels S := by
    ext e
    simp only [mem_filter,d.shore.mem_cut_iff,mem_univ,true_and]
    tauto
  rw [he,d.G.shoreGraph_cut d.C d.pos (A := d.labels) Subset.rfl]
  unfold RestrictedNonempty.labels
  rw [linksBetween_internal_cut (lift_subset d S)]
  rfl

private lemma lift_project {G : Graph} {C S : Shore G} (hn : 0 < C.card) (hS : S ⊆ C) :
    G.liftShore C (G.projectShore C S) = S := by
  ext v
  by_cases hv : v ∈ C
  · rw [G.mem_liftShore_iff C hn hv]
    simp only [projectShore,mem_filter,mem_univ,true_and,G.shoreVertex_shoreIndex C hn hv]
  · refine iff_of_false ?_ (fun h => hv (hS h))
    intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact hv (G.shoreVertex_mem C i)

private lemma lift_univ {G : Graph} {C : Shore G} (hn : 0 < C.card) : G.liftShore C univ = C := by
  have he : G.projectShore C C = univ := eq_univ_of_forall (fun i => mem_filter.mpr ⟨mem_univ _,G.shoreVertex_mem C i⟩)
  exact he ▸ lift_project hn (Subset.rfl : C ⊆ C)

private def positiveRegion : WordQuery RestrictedInput.word (fun d => [decide (1 < d.C.card)]) :=
  let raw := WordQuery.id RestrictedInput.word
  (WordQuery.const RestrictedInput.word (natWord 1)).compareNat raw.right.left.maskTicks.natValue

private def attachLiftArgs : Machine :=
  let src := (Machine.keepFrameContext.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let out := Machine.takeFramePayload.compose Machine.dropBit
  src.pairOutput out

private def liftReply : Machine :=
  let tag := Machine.takeFramePayload.compose Machine.firstBit
  let accepted := (Machine.constantWord [true]).concatOutput (attachLiftArgs.compose liftShoreMask.machine)
  tag.chooseQuery accepted (Machine.constantWord [false])

private lemma lift_reply_false (d : RestrictedNonempty) : liftReply.runs (frameWord d.word [false]) [false] := by
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload d.word [false]) (Machine.runs_firstBit false [])
  exact Machine.runs_chooseQuery _ _ _ h (fun h => by contradiction) (fun _ => Machine.runs_constantWord _ _)

private lemma lift_reply_true (d : RestrictedNonempty) (W : Shore d.shore) :
    liftReply.runs (frameWord d.word (true :: setWord W)) (true :: setWord (d.G.liftShore d.C W)) := by
  let w := frameWord d.word (true :: setWord W)
  let a : LiftShoreArgs := ⟨d.G,d.C,W,d.pos⟩
  have hPayload := Machine.runs_takeFramePayload d.word (true :: setWord W)
  have ht := Machine.runs_compose _ _ _ _ _ hPayload (Machine.runs_firstBit true (setWord W))
  have hArgs : attachLiftArgs.runs w a.word := Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext d.word (true :: setWord W))
      (Machine.runs_takeFramePayload (graphWord d.G) (frameWord (setWord d.C) (ratWord d.bound))))
      (Machine.runs_keepFrameContext (setWord d.C) (ratWord d.bound)))
    (Machine.runs_compose _ _ _ _ _ hPayload (Machine.runs_dropBit true (setWord W)))
  exact Machine.runs_chooseQuery _ _ _ ht
    (fun _ => Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord w [true])
      (Machine.runs_compose _ _ _ _ _ hArgs (liftShoreMask.runs a))) (fun h => by contradiction)

def MachineRestrictedCut : Machine :=
  let solve := restrictedRequest.machine.compose MachineCutThreshold
  let result := (Machine.identityWord.pairOutput solve).compose liftReply
  positiveRegion.machine.chooseQuery result (Machine.constantWord [false])

theorem restricted_cut_threshold (G : Graph) (C : Shore G) (bound : ℚ) :
    (MachineRestrictedCut.runs (frameWord (graphWord G) (frameWord (setWord C) (ratWord bound))) [false] ∧
      ∀ S ⊂ C, S.Nonempty → bound ≤ G.price (linksBetween G S (C \ S))) ∨
    ∃ S ⊂ C, S.Nonempty ∧ G.price (linksBetween G S (C \ S)) < bound ∧
      MachineRestrictedCut.runs (frameWord (graphWord G) (frameWord (setWord C) (ratWord bound))) (true :: setWord S) := by
  let input : RestrictedInput := ⟨G,C,bound⟩
  have hRegion := positiveRegion.runs input
  by_cases h : 1 < C.card
  · let d : RestrictedNonempty := ⟨input,Nat.zero_lt_of_lt h⟩
    have hp : 1 < input.C.card := h
    rw [decide_eq_true hp] at hRegion
    have start (w : Word) (hw : MachineCutThreshold.runs (frameWord (graphWord d.priced) (ratWord bound)) w) :
        let solve := restrictedRequest.machine.compose MachineCutThreshold
        (Machine.identityWord.pairOutput solve).runs d.word (frameWord d.word w) :=
      Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord d.word)
        (Machine.runs_compose _ _ _ _ _ (restrictedRequest.runs d) hw)
    rcases cut_threshold d.priced bound with ⟨hRun,hLower⟩ | ⟨S,hS,hLow,hRun⟩
    · refine Or.inl ⟨Machine.runs_chooseQuery _ _ _ hRegion (fun _ =>
        Machine.runs_compose _ _ _ _ _ (start _ hRun) (lift_reply_false d)) (fun h => by contradiction),?_⟩
      intro S hS hNon
      let W := G.projectShore C S
      have he : G.liftShore C W = S := lift_project d.pos hS.le
      have hW : d.priced.proper W := by
        refine ⟨?_,fun h => hS.ne (he.symm.trans (h ▸ lift_univ d.pos))⟩
        obtain ⟨v,hv⟩ := hNon
        exact ⟨G.shoreIndex C d.pos v,(G.mem_liftShore_iff C d.pos (hS.le hv)).mp (he.symm ▸ hv)⟩
      have hPrice := (hLower W hW).trans_eq (price_lifted d W)
      rwa [he] at hPrice
    · let W := G.liftShore C S
      have hW : W ⊂ C := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨lift_subset d S,?_⟩
        intro he
        apply hS.2
        apply eq_univ_of_forall
        intro v
        have hv : G.shoreVertex C v ∈ W := he.symm ▸ G.shoreVertex_mem C v
        have hIndex := (G.mem_liftShore_iff C d.pos (G.shoreVertex_mem C v)).mp hv
        rwa [G.shoreIndex_shoreVertex C d.pos v] at hIndex
      have hWN : W.Nonempty := by obtain ⟨v,hv⟩ := hS.1; exact ⟨G.shoreVertex C v,mem_map.mpr ⟨v,hv,rfl⟩⟩
      refine Or.inr ⟨W,hW,hWN,(price_lifted d S).symm.trans_lt hLow,?_⟩
      exact Machine.runs_chooseQuery _ _ _ hRegion (fun _ =>
        Machine.runs_compose _ _ _ _ _ (start _ hRun) (lift_reply_true d S)) (fun h => by contradiction)
  · have hp : ¬ 1 < input.C.card := h
    rw [decide_eq_false hp] at hRegion
    refine Or.inl ⟨Machine.runs_chooseQuery _ _ _ hRegion (fun h => by contradiction)
      (fun _ => Machine.runs_constantWord input.word [false]),?_⟩
    intro S hS hNon
    have hh := card_lt_card hS
    have hc := card_pos.mpr hNon
    omega

end WeightedECSS.Frontier
