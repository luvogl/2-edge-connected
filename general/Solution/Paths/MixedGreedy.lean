module

public import Solution.Paths.BlockDefinitions
import Solution.Paths.BlockExtremes
import Solution.Paths.QuotientBlocks
import Solution.Paths.Retention
import Solution.Paths.MixedSelection

/-! A single pass removes each redundant link while preserving the retention conditions. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

variable (G : Graph)

private lemma retained_mono {P X A B : Edges G} (hAB : A ⊆ B) (hBX : B ⊆ X) (hA : G.retained P X A) :
    G.retained P X B := by
  refine ⟨hBX,?_⟩
  intro C hC
  obtain ⟨hCore,hExt,hPairs⟩ := hA.2 C hC
  refine ⟨⟨hCore.1,qConnected_mono G hAB hCore.2.1,fun c hc => qConnected_mono G hAB (hCore.2.2 c hc)⟩,
    fun c hc => extremes_mono G hAB (hExt c hc),?_⟩
  intro hcard hX
  exact (hPairs hcard hX).trans (card_le_card (filter_subset_filter _ hAB))

private lemma block_of_retained {P X Y : Edges G} (h : G.retained P X Y) {B : Groups G} (hB : G.block P X B) :
    G.block P Y B := by
  refine ⟨hB.1,(h.2 B hB).1,?_⟩
  intro D hDP hBD hD
  exact hB.2.2 D hDP hBD ⟨hD.1,qConnected_mono G h.1 hD.2.1,fun d hd => qConnected_mono G h.1 (hD.2.2 d hd)⟩

private lemma retained_trans {P X Y Z : Edges G} (hp : G.paths P)
    (hXY : G.retained P X Y) (hYZ : G.retained P Y Z) : G.retained P X Z := by
  refine ⟨hYZ.1.trans hXY.1,?_⟩
  intro B hB
  obtain ⟨_,hExt,hPair⟩ := hXY.2 B hB
  obtain ⟨hCore,hExt',hPair'⟩ := hYZ.2 B (block_of_retained G hXY hB)
  exact ⟨hCore,fun v hv => extremes_trans G hp (hB.1 hv) (hExt v hv) (hExt' v hv),
    fun hc hcard => hPair' hc (hPair hc hcard)⟩

@[expose] def Graph.pruneLink (P X Y : Edges G) (e : E G) : Edges G := by
  classical
  exact if G.retained P X (Y.erase e) then Y.erase e else Y

private lemma pruneLink_subset (P X Y : Edges G) (e : E G) : G.pruneLink P X Y e ⊆ Y := by
  unfold pruneLink
  split
  · exact erase_subset _ _
  · exact Subset.rfl

private lemma pruneLink_retained {P X Y : Edges G} (hY : G.retained P X Y) (e : E G) :
    G.retained P X (G.pruneLink P X Y e) := by
  unfold pruneLink
  split
  · assumption
  · exact hY

private lemma prune_fold_spec {P X A : Edges G} (hA : G.retained P X A) (l : List (E G)) :
    let Y := l.foldl (G.pruneLink P X) A
    Y ⊆ A ∧ G.retained P X Y ∧ ∀ e ∈ l, e ∈ Y → ¬ G.retained P X (Y.erase e) := by
  induction l generalizing A with
  | nil => exact ⟨Subset.rfl,hA,by simp⟩
  | cons e l ih =>
    let A' := G.pruneLink P X A e
    let Y := l.foldl (G.pruneLink P X) A'
    obtain ⟨hSub,hKeep,hMinimal⟩ := ih (pruneLink_retained G hA e)
    have hYA : Y ⊆ A := hSub.trans (pruneLink_subset G P X A e)
    refine ⟨hYA,hKeep,?_⟩
    intro f hf hfY
    rcases List.mem_cons.mp hf with rfl | hf
    · intro hf'
      have hErase : G.retained P X (A.erase f) := retained_mono G (erase_subset_erase _ hYA)
        ((erase_subset _ _).trans hA.1) hf'
      have he : A' = A.erase f := ite_eq_left hErase
      have hfA : f ∈ A' := hSub hfY
      rw [he] at hfA
      exact (notMem_erase _ _) hfA
    · exact hMinimal f hf hfY

/-- Deterministic pruning attains the mixed budget and maintains the block certificate. -/
theorem prune_mixed_links_spec (P X : Edges G) (hp : G.paths P) (I : Groups G)
    (hI : I ⊆ G.components P) (hIs : ∀ D ∈ I, D.card = 1) :
    let Y := (List.finRange G.m).foldl (G.pruneLink P X) X
    G.retained P X Y ∧ Y.card ≤ 2 * I.card + 4 * (G.components P \ I).card := by
  obtain ⟨A,hA,_⟩ := G.exists_mixed_links P X hp I hI hIs
  have hXX := retained_mono G hA.1 Subset.rfl hA
  let Y := (List.finRange G.m).foldl (G.pruneLink P X) X
  obtain ⟨_,hY,hMin⟩ := prune_fold_spec G hXX (List.finRange G.m)
  obtain ⟨Z,hZ,hSmall⟩ := G.exists_mixed_links P Y hp I hI hIs
  have hZY : Z = Y := by
    apply Subset.antisymm hZ.1
    intro e he
    by_contra heZ
    have hSub : Z ⊆ Y.erase e := fun f hf => mem_erase.mpr ⟨fun h => heZ (h ▸ hf),hZ.1 hf⟩
    have hRet := retained_mono G hSub ((erase_subset _ _).trans hY.1) (retained_trans G hp hY hZ)
    exact hMin e (List.mem_finRange e) he hRet
  refine ⟨hY,?_⟩
  change Y.card ≤ 2 * I.card + 4 * (G.components P \ I).card
  rw [← hZY]
  exact hSmall

end WeightedECSS
