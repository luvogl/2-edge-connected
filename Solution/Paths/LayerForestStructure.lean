module

public import Model
public import Solution.Paths.Ports
import Solution.Graph.Connectivity
import Solution.Graph.EvenPieces
import Solution.Graph.ForestPaths
import Solution.Graph.Parity
import Solution.Graph.RobustConnectivity
import Solution.Graph.SpanningForest
import Solution.Paths.LayeredMatching
import Solution.Paths.TerminalLinks
import Solution.Paths.Unbiased

/-! Strictly advancing arcs cannot close a physical cycle. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph) {l : ℕ} {s : G.levelState l} {x : Point G}

private lemma arc_cross_iff (a : Arc G) (S : Shore G) :
    (¬ ((G.ends a.1).1 ∈ S ↔ (G.ends a.1).2 ∈ S)) ↔
      ¬ ((G.arcEnds a).1 ∈ S ↔ (G.arcEnds a).2 ∈ S) := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [arcEnds,iff_comm]

lemma matching_ascending_forest {M : Arcs G} (hfree : G.forest G.free) (hM : G.matching s x M)
    (rank : FreeComponent G → ℕ)
    (hrank : ∀ a ∈ M, rank (G.comp (G.arcEnds a).1) < rank (G.comp (G.arcEnds a).2)) :
    G.forest (G.free ∪ M.image Prod.fst) := by
  classical
  intro e he
  refine ⟨he,fun hj => ?_⟩
  obtain ⟨C,hC,heC,hEven,_⟩ := exists_even_piece_of_nonbridge G he hj
  let D := M.filter fun a => a.1 ∈ C
  have hD : D.Nonempty := by
    by_contra hn
    have hsub : C ⊆ G.free := by
      intro f hf
      rcases mem_union.mp (hC hf) with hfF | hfM
      · exact hfF
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hfM
        exact (hn ⟨a,mem_filter.mpr ⟨ha,hf⟩⟩).elim
    have hbridge := forest_mono G hfree hsub e heC
    obtain ⟨S,_,hS⟩ := bridge_cut G hbridge
    have hh := cut_odd_iff G C S
    rw [hS,hEven,inter_empty,card_empty,card_singleton] at hh
    norm_num at hh
  obtain ⟨a,ha,hmax⟩ := exists_max_image D (fun a => rank (G.comp (G.arcEnds a).2)) hD
  obtain ⟨haM,haC⟩ := mem_filter.mp ha
  let V := G.comp (G.arcEnds a).2
  let S := V.val
  have ha_head : (G.arcEnds a).2 ∈ S := (vertex_mem_freeComponent G _ _).mpr rfl
  have ha_tail : (G.arcEnds a).1 ∉ S := fun h =>
    arc_components_ne G a (positiveArc G a (hM.1 a haM)).1 ((vertex_mem_freeComponent G _ _).mp h)
  have haCut : a.1 ∈ G.cut C S := (mem_cut_iff G _ _ _).mpr
    ⟨haC,(arc_cross_iff G a S).mpr fun h => ha_tail (h.mpr ha_head)⟩
  have hCutEven : Even (G.cut C S).card := by
    have h := cut_odd_iff G C S
    rw [hEven,inter_empty,card_empty] at h
    exact Nat.not_odd_iff_even.mp fun ho => (by decide : ¬ Odd 0) (h.mp ho)
  have hpos := card_pos.mpr (show (G.cut C S).Nonempty from ⟨a.1,haCut⟩)
  have h₂ : 2 ≤ (G.cut C S).card := by have h := Nat.even_iff.mp hCutEven; omega
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < ((G.cut C S).erase a.1).card by
    rw [card_erase_of_mem haCut]
    omega)
  obtain ⟨hfne,hfCut⟩ := mem_erase.mp hf
  obtain ⟨hfC,hcross⟩ := (mem_cut_iff G _ _ _).mp hfCut
  have hfM : f ∈ M.image Prod.fst := by
    apply (mem_union.mp (hC hfC)).resolve_left
    intro hfF
    have hh := (mem_cut_iff G _ _ _).mpr ⟨hfF,hcross⟩
    have hnil : G.cut G.free S = ∅ := cut_component G G.free (G.arcEnds a).2
    rw [hnil] at hh
    exact notMem_empty _ hh
  obtain ⟨b,hbM,rfl⟩ := mem_image.mp hfM
  have hbne : b ≠ a := fun h => hfne (congrArg Prod.fst h)
  have hb_head : (G.arcEnds b).2 ∉ S := fun h =>
    (hM.2 b hbM a haM hbne).2 ((vertex_mem_freeComponent G _ _).mp h)
  have hb_tail : (G.arcEnds b).1 ∈ S := by
    by_contra hn
    exact (arc_cross_iff G b S).mp hcross (iff_of_false hn hb_head)
  have hbRank := hrank b hbM
  rw [(vertex_mem_freeComponent G _ _).mp hb_tail] at hbRank
  exact (not_lt_of_ge (hmax b (mem_filter.mpr ⟨hbM,hfC⟩))) hbRank

/-- An advancing subset survives when the matching is extended to a maximal path forest. -/
lemma exists_trimmed_matching {M D : Arcs G} (hl : 3 ≤ l) (hP : G.paths G.free)
    (hM : G.matching s x M) (hDM : D ⊆ M) (rank : FreeComponent G → ℕ)
    (hrank : ∀ a ∈ D, rank (G.comp (G.arcEnds a).1) < rank (G.comp (G.arcEnds a).2)) :
    ∃ A, G.trimmed M A ∧ G.pathOutcome (G.free ∪ A) ∧ D.card ≤ A.card := by
  classical
  have hD : G.matching s x D := ⟨fun a ha => hM.1 a (hDM ha),
    fun a ha b hb hn => hM.2 a (hDM ha) b (hDM hb) hn⟩
  have hforest := matching_ascending_forest G hP.1 hD rank hrank
  obtain ⟨T,hbase,hT,hTf,hspan⟩ := exists_spanning_forest_extension G hforest
    (union_subset_union Subset.rfl (image_subset_image hDM))
  let A := T \ G.free
  have hfree : G.free ⊆ T := subset_union_left.trans hbase
  have heq : G.free ∪ A = T := union_sdiff_of_subset hfree
  have hAM : A ⊆ M.image Prod.fst := fun e he =>
    (mem_union.mp (hT (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
  have hpath : G.paths (G.free ∪ A) := by
    rw [heq]
    exact ⟨hTf,fun v => (degree_mono G hT v).trans (matching_union_degree G hP hM v)⟩
  have hAterminal (e : E G) (he : e ∈ A) : e ∈ G.terminalLinks := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hAM he)
    exact (positiveArc G a (hM.1 a ha)).1
  have hSize : D.card ≤ A.card := by
    have hpart : D.image Prod.fst ⊆ A := by
      intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have ht := (positiveArc G a (hD.1 a ha)).1
      have hLo := (terminalLinks_spec G).mp ht |>.1
      have hL := ((mem_filter.mp hLo).1 : a.1 ∈ G.links)
      exact mem_sdiff.mpr ⟨hbase (mem_union_right _ he),(mem_sdiff.mp hL).2⟩
    have hi := (matching_label_injective G hl hM).mono (show (↑D : Set (Arc G)) ⊆ M from hDM)
    exact (card_image_of_injOn hi).symm.trans_le (card_le_card hpart)
  refine ⟨A,⟨hAM,hpath,?_⟩,⟨subset_union_left,?_,hpath⟩,hSize⟩
  · intro e he
    rw [heq]
    exact hspan _ _ (joined_of_mem G (mem_union_right _ (mem_sdiff.mp he).1))
  · intro e he
    exact hAterminal e ((mem_union.mp (mem_sdiff.mp he).1).resolve_left (mem_sdiff.mp he).2)

end BoundedWeights
