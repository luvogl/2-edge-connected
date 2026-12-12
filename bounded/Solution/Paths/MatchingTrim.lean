module

public import Solution.Graph.ForestScan
public import Solution.Paths.LayerCycleTrim
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Graph.ForestPaths
import Solution.Paths.LayeredMatching
import Solution.Paths.TerminalLinks

/-! The scan's maximal forest has the same size as the forest obtained by a layer cut. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def Graph.trimMatching (G : Graph) (M : Arcs G) : Edges G :=
  G.forestScan (M.image Prod.fst) G.free \ G.free

lemma Graph.trimMatching_spec (G : Graph) {l : ℕ} {s : G.levelState l} {x : Point G} {M : Arcs G}
    (hl : 3 ≤ l) (hP : G.paths G.free) (hM : G.matching s x M) :
    let A := G.trimMatching M
    G.trimmed M A ∧ G.pathOutcome (G.free ∪ A) ∧ (M.card : ℝ) ≤ (A.card:ℝ) + G.k/(l:ℝ) := by
  let S := M.image Prod.fst
  let B := G.forestScan S G.free
  let A := G.trimMatching M
  obtain ⟨hF,hSub,hForest,hSpan⟩ := G.forestScan_spec S G.free hP.1
  have hBA : G.free ∪ A = B := union_sdiff_of_subset hF
  have hA : A ⊆ S := fun e he =>
    (mem_union.mp (hSub (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
  have hp : G.paths B := ⟨hForest,fun v => (degree_mono G hSub v).trans (matching_union_degree G hP hM v)⟩
  refine ⟨⟨hA,hBA.symm ▸ hp,?_⟩,⟨subset_union_left,?_,hBA.symm ▸ hp⟩,?_⟩
  · intro e he
    rw [hBA]
    exact hSpan e (mem_sdiff.mp he).1
  · intro e he
    have heA := (mem_union.mp (mem_sdiff.mp he).1).resolve_left (mem_sdiff.mp he).2
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hA heA)
    exact (positiveArc G a (hM.1 a ha)).1
  · obtain ⟨D,hD,hDP,hBound⟩ := exists_sparse_cycle_trim G hl hP hM
    let C := G.free ∪ D
    have hDC : C ⊆ G.free ∪ S := union_subset_union Subset.rfl hD.1
    have hZ (e : E G) (he : e ∈ G.free ∪ S) : G.joined B (G.ends e).1 (G.ends e).2 := by
      rcases mem_union.mp he with he | he
      · exact joined_of_mem G (hF he)
      · exact hSpan e he
    have hO (e : E G) (he : e ∈ G.free ∪ S) : G.joined C (G.ends e).1 (G.ends e).2 := by
      by_cases h : e ∈ C
      · exact joined_of_mem G h
      · have hS := (mem_union.mp he).resolve_left (fun he => h (mem_union_left D he))
        exact hD.2.2 e (mem_sdiff.mpr ⟨hS,fun heD => h (mem_union_right G.free heD)⟩)
    have hCard := G.forest_card_of_spans hForest hDP.2.2.1 hSub hDC hZ hO
    have hFA : Disjoint G.free A := Disjoint.symm sdiff_disjoint
    have hFD : Disjoint G.free D := by
      apply disjoint_left.mpr
      intro e hFree he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hD.1 he)
      have hTerminal := (positiveArc G a (hM.1 a ha)).1
      have hLink := lo_subset_links G ((terminalLinks_spec G).mp hTerminal).1
      exact (mem_sdiff.mp hLink).2 hFree
    change B.card = (G.free ∪ D).card at hCard
    rw [← hBA,card_union_of_disjoint hFA,card_union_of_disjoint hFD] at hCard
    have heq : A.card = D.card := by omega
    exact heq.symm ▸ hBound

end BoundedWeights
