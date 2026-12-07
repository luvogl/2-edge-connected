module

public import Solution.ThinSets.CoverResult
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms

/-! Exact polynomial-time optimization of the minimum thin-cover ratio. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

namespace ThinInput

@[expose] def CoverPoint.toSelected {b : ℕ} (p : CoverPoint b)
    (h : (p.input.G.coverTree p.input.T p.input.tree.1 p.input.r p.input.U b).assignment p.assignment) : SelectedCover where
  input := p.input
  q := p.q
  chosen := p.shadows
  active i hi := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
    exact ((h.1 v).1 i hv).1

lemma CoverPoint.family_eq {b : ℕ} (p : CoverPoint b)
    (h : (p.input.G.coverTree p.input.T p.input.tree.1 p.input.r p.input.U b).assignment p.assignment) :
    (p.toSelected h).family = (p.input.G.stateLabels p.input.T p.input.r p.assignment).shadows := by
  ext P
  change P ∈ p.shadows.image (p.input.G.shadowPath p.input.T) ↔
    P ∈ (univ : Finset (V p.input.G)).biUnion (fun v => (p.assignment v).indices.image (p.input.G.shadowPath p.input.T))
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_image_of_mem _ hv⟩
  · intro hm
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨i,mem_biUnion.mpr ⟨v,mem_univ _,hi⟩,rfl⟩

noncomputable def coverOptimizer (b : ℕ) : Machine :=
  let point := (coverLPWriter b).machine.compose Machine.optimizeLinearProgram
  let framed := point.pairOutput Machine.identityWord
  let labels := (selectedShadows b).machine.pairOutput Machine.takeFramePayload
  framed.compose (labels.compose selectedResult.machine)

theorem coverOptimizer_correct (b : ℕ) : Optimizes (coverOptimizer b) b := by
  intro a q
  obtain ⟨s,hs,hMin,hOpt⟩ := a.runs_coverLP b q
  let p : CoverPoint b := ⟨a,q,s⟩
  let selected := p.toSelected hs
  let L := a.G.stateLabels a.T a.r s
  have hCover : a.G.pricedCover a.T b a.U L.shadows (L.backups a.U) :=
    Graph.CoverLabels.priced_cover (a.G.stateLabels_valid a.tree.1 a.reference hs) a.tree.1 a.reference
  have hFamily : selected.family = L.shadows := p.family_eq hs
  have hPreferred := a.G.preferredDrop_valid (q := q) hCover
  let W := a.G.preferredDrop a.U selected.family q
  refine ⟨selected.family,W,?_,?_,?_⟩
  · rw [hFamily]
    simpa only [W,hFamily] using hPreferred.1
  · intro D Z hDZ
    have hBetter := hPreferred.2.trans (hMin D Z hDZ)
    simpa only [W,hFamily] using hBetter
  · let input := requestWord (a,q)
    have hLP := (coverLPWriter b).runs (a,q)
    have hPoint := Machine.runs_compose _ _ _ _ _ hLP hOpt
    have hFramed := Machine.runs_pairOutput _ _ input _ _ hPoint (Machine.runs_identityWord input)
    have hSelected := (selectedShadows b).runs p
    have hWord := Machine.runs_takeFramePayload (vectorWord p.vector) input
    have hLabels := Machine.runs_pairOutput _ _ p.word _ _ hSelected hWord
    exact Machine.runs_compose _ _ _ _ _ hFramed (Machine.runs_compose _ _ _ _ _ hLabels (selectedResult.runs selected))

end ThinInput

theorem thin_ratio (b : ℕ) (hb : 1 ≤ b) :
    ∃ M : Machine, ∀ (G : Graph) (T : Edges G) (r : V G) (U : Finset (Edges G)),
      G.treeFor T → G.reference T r U → ∃ C, G.eligible T b U C ∧
        G.ratio T U C = G.h T b U ∧ 0 < G.h T b U ∧ G.h T b U ≤ 1 ∧
        M.runs (graphWord G ++ setWord T ++ natWord r.val ++ familyWord U)
          (ratWord (G.h T b U) ++ familyWord C) := by
  refine ⟨ThinInput.ratioMachine (ThinInput.coverOptimizer b),?_⟩
  intro G T r U hT hU
  exact ThinInput.runs_ratioMachine _ (ThinInput.coverOptimizer_correct b) hb ⟨G,T,r,U,hT,hU⟩

end BoundedWeights
