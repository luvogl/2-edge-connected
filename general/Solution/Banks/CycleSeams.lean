module

public import Solution.Banks.CycleSelection
public import Solution.Banks.OpenCycles
public import Solution.Banks.DisjointPaths
import Solution.Banks.MaskVerticesEncoding
import all Solution.Banks.CycleSelection
import all Solution.Banks.SeedEncoding
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
import Mathlib.Tactic

/-! Open the vertex-disjoint cycles at their minimum physical representatives. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def cycleBlock (G : Graph) (K : Edges G) (e : E G) : Edges G :=
  G.componentEdges K (G.component K (G.ends e).1)

private def cycleSeams (G : Graph) (K : Edges G) : Edges G :=
  K.filter fun e => ∀ f ∈ cycleBlock G K e, e ≤ f

private def coveredByRoute (G : Graph) (P : Edges G) (s : E G) (v : V G) : Prop :=
  v = (G.ends s).1 ∨ v = (G.ends s).2 ∨
    ∃ e f, e ≠ f ∧ e ∈ G.cut P {v} ∧ f ∈ G.cut P {v} ∧
      e ∈ G.path P (G.ends s).1 (G.ends s).2 ∧ f ∈ G.path P (G.ends s).1 (G.ends s).2

private theorem cycle_block_eq (G : Graph) (W : Finset (Edges G))
    (hDis : (W : Set (Edges G)).PairwiseDisjoint G.maskVertices)
    {B : Edges G} (hB : B ∈ W)
    (hConn : ∀ a b, a ∈ G.maskVertices B → b ∈ G.maskVertices B → G.joined B a b)
    {e : E G} (he : e ∈ B) :
    cycleBlock G (W.biUnion id) e = B := by
  let K := W.biUnion id
  let V := G.maskVertices B
  have heV := G.maskVertices_edge he
  have hK (f : E G) (hf : f ∈ K) :
      f ∈ B ∨ ((G.ends f).1 ∉ V ∧ (G.ends f).2 ∉ V) := by
    obtain ⟨A,hA,hfA⟩ := mem_biUnion.mp hf
    by_cases h : A = B
    · exact Or.inl (h ▸ (show f ∈ A from hfA))
    · have hEnds := G.maskVertices_edge (show f ∈ A from hfA)
      exact Or.inr ⟨fun h0 => disjoint_left.mp (hDis hA hB h) hEnds.1 h0,
        fun h0 => disjoint_left.mp (hDis hA hB h) hEnds.2 h0⟩
  have hVC : G.component K (G.ends e).1 = V := by
    have hCut : G.cut K V = ∅ := by
      apply (G.cut_eq_empty_iff _ _).mpr
      intro f hf
      rcases hK f hf with hfB | hn
      · exact iff_of_true (G.maskVertices_edge hfB).1 (G.maskVertices_edge hfB).2
      · exact iff_of_false hn.1 hn.2
    ext v
    rw [G.mem_component_iff]
    refine ⟨fun h => ((G.joined_iff _ _ _).mp h V hCut).mp heV.1,fun h => ?_⟩
    exact G.joined_mono (fun f hf => mem_biUnion.mpr ⟨B,hB,hf⟩) (hConn _ v heV.1 h)
  change G.componentEdges K (G.component K (G.ends e).1) = B
  rw [hVC]
  ext f
  rw [G.mem_componentEdges]
  exact ⟨fun h => (hK f h.1).resolve_right (fun hn => hn.1 h.2),
    fun hf => ⟨mem_biUnion.mpr ⟨B,hB,hf⟩,(G.maskVertices_edge hf).1⟩⟩

private structure OpenedCycles (G : Graph) (A : Edges G) (Unused : Shore G) (K : Edges G) : Prop where
  seams_subset : cycleSeams G K ⊆ K
  cycle_subset : K ⊆ A
  paths : G.paths (K \ cycleSeams G K)
  seam_joined : ∀ e ∈ cycleSeams G K, G.joined (K \ cycleSeams G K) (G.ends e).1 (G.ends e).2
  coverage : ∀ f ∈ K \ cycleSeams G K, ∃ s ∈ cycleSeams G K,
    coveredByRoute G (K \ cycleSeams G K) s (G.ends f).1 ∧
      coveredByRoute G (K \ cycleSeams G K) s (G.ends f).2
  mask_count : K.card = (Unusedᶜ : Shore G).card
  seam_count : 4*(cycleSeams G K).card ≤ (Unusedᶜ : Shore G).card

private theorem cycles_opened (a : SeedData) (U : Shore a.graph) (K : Edges a.graph)
    (hInj : Set.InjOn a.graph.unorderedEnds (a.labels : Set (E a.graph)))
    (hs : cycleCollection a U K) : OpenedCycles a.graph a.labels U K := by
  let G := a.graph
  obtain ⟨W,hDis,rfl,hUnused,hW⟩ := hs
  let K := W.biUnion id
  have hWD : (W : Set (Edges G)).PairwiseDisjoint id := by
    intro B hB D hD hne
    apply disjoint_left.mpr
    intro e he hf
    exact disjoint_left.mp (hDis hB hD hne) (G.maskVertices_edge he).1 (G.maskVertices_edge hf).1
  have hC (B : Edges G) (hB : B ∈ W) :
      B ⊆ a.labels ∧ B.card = (G.maskVertices B).card ∧ 4 ≤ B.card ∧
        ∀ x y, x ∈ G.maskVertices B → y ∈ G.maskVertices B → G.joined B x y := by
    obtain ⟨v,p,hP,hLength,rfl⟩ := hW B hB
    refine ⟨filter_subset _ _,(G.walk_labels_card hInj hP.isTrail).trans (G.cycle_label_vertices_card hP).symm,
      (G.walk_labels_card hInj hP.isTrail).symm ▸ hLength,?_⟩
    intro x y
    rw [G.walk_label_vertices hP.not_nil]
    intro hx hy
    exact G.walkLabels_joined p (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have hK : K ⊆ a.labels := fun e he => by
    obtain ⟨B,hB,he⟩ := mem_biUnion.mp he
    exact (hC B hB).1 he
  let first (B : Edges G) : Edges G :=
    if h : B.Nonempty then {B.min' h} else ∅
  let O (B : Edges G) : Edges G := B \ first B
  have hFirst (B : Edges G) (hB : B ∈ W) : B.Nonempty :=
    card_pos.mp (by have := (hC B hB).2.2.1; omega)
  have hMemSeam (B : Edges G) (hB : B ∈ W) (e : E G) (he : e ∈ B) :
      e ∈ cycleSeams G K ↔ e = B.min' (hFirst B hB) := by
    have hE := cycle_block_eq G W hDis hB (hC B hB).2.2.2 he
    have heK : e ∈ K := mem_biUnion.mpr ⟨B,hB,he⟩
    simp only [cycleSeams,mem_filter,heK,true_and]
    change (∀ f ∈ cycleBlock G (W.biUnion id) e, e ≤ f) ↔ _
    change cycleBlock G (W.biUnion id) e = B at hE
    rw [hE]
    exact ⟨fun h => le_antisymm (h _ (min'_mem _ _)) (min'_le _ _ he),
      fun h _ hf => h ▸ min'_le _ _ hf⟩
  have hS : cycleSeams G K = W.biUnion first := by
    ext e
    constructor
    · intro he
      obtain ⟨B,hB,heB⟩ := mem_biUnion.mp (mem_filter.mp he).1
      have h := (hMemSeam B hB e heB).mp he
      exact mem_biUnion.mpr ⟨B,hB,by simp [first,hFirst B hB,h]⟩
    · intro he
      obtain ⟨B,hB,heB⟩ := mem_biUnion.mp he
      have hN := hFirst B hB
      have h : e = B.min' hN := by simpa only [first,hN,dite_true,mem_singleton] using heB
      exact (hMemSeam B hB e (h.symm ▸ min'_mem _ _)).mpr h
  have hO : K \ cycleSeams G K = W.biUnion O := by
    ext e
    constructor
    · intro h
      obtain ⟨he,hNo⟩ := mem_sdiff.mp h
      obtain ⟨B,hB,heB⟩ := mem_biUnion.mp he
      have h : e ≠ B.min' (hFirst B hB) := fun h => hNo ((hMemSeam B hB e heB).mpr h)
      exact mem_biUnion.mpr ⟨B,hB,mem_sdiff.mpr ⟨heB,by simpa only [first,hFirst B hB,dite_true,mem_singleton] using h⟩⟩
    · intro h
      obtain ⟨B,hB,he⟩ := mem_biUnion.mp h
      obtain ⟨heB,hn⟩ := mem_sdiff.mp he
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨B,hB,heB⟩,fun h => hn ?_⟩
      simp only [first,hFirst B hB,dite_true,mem_singleton]
      exact (hMemSeam B hB e heB).mp h
  have hOP (B : Edges G) (hB : B ∈ W) :
      let s := B.min' (hFirst B hB)
      G.paths (O B) ∧ G.maskVertices (O B) = G.maskVertices B ∧
      (∀ x y, x ∈ G.maskVertices B → y ∈ G.maskVertices B → G.joined (O B) x y) ∧
      G.path (O B) (G.ends s).1 (G.ends s).2 = O B := by
    dsimp only
    have hEq : O B = B.erase (B.min' (hFirst B hB)) := by ext f; simp [O,first,hFirst B hB,mem_erase,and_comm]
    have he : B.min' (hFirst B hB) ∈ B := min'_mem _ _
    obtain ⟨v,p,hP,_,hB'⟩ := hW B hB
    have he' : B.min' (hFirst B hB) ∈ G.walkLabels p := by
      have hSub : B ⊆ G.walkLabels p := hB'.subset
      exact hSub he
    have hh := G.open_cycle hInj hP he'
    have hOB : O B = (G.walkLabels p).erase (B.min' (hFirst B hB)) :=
      hEq.trans (congrArg (fun A => A.erase (B.min' (hFirst B hB))) hB')
    rw [hOB]
    exact ⟨hh.1,hh.2.1.trans (congrArg G.maskVertices hB').symm,
      (fun x y hx hy => hh.2.2.1 x y ((congrArg G.maskVertices hB') ▸ hx)
        ((congrArg G.maskVertices hB') ▸ hy)),hh.2.2.2⟩
  have hPaths : G.paths (K \ cycleSeams G K) := by
    have hh : W.biUnion O = (W.image O).biUnion id := by
      ext e
      simp only [mem_biUnion,mem_image,id_eq]
      exact ⟨fun ⟨B,hB,he⟩ => ⟨O B,⟨B,hB,rfl⟩,he⟩,
        fun ⟨_,⟨B,hB,rfl⟩,he⟩ => ⟨B,hB,he⟩⟩
    rw [hO,hh]
    apply G.paths_of_disjoint_masks
    · intro B hB D hD hNe
      obtain ⟨B₀,hB₀,hEq₀⟩ := mem_image.mp hB
      obtain ⟨D₀,hD₀,hEq₁⟩ := mem_image.mp hD
      rw [← hEq₀,← hEq₁]
      exact (hDis hB₀ hD₀ (fun h => hNe (hEq₀.symm.trans ((congrArg O h).trans hEq₁)))).mono
        (G.maskVertices_mono sdiff_subset) (G.maskVertices_mono sdiff_subset)
    · intro B hB
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hB
      exact (hOP D hD).1
  have hCount : K.card = (Uᶜ : Shore G).card := by
    rw [hUnused,compl_compl,card_biUnion hDis]
    change (W.biUnion id).card = _
    rw [card_biUnion hWD]
    exact sum_congr rfl fun B hB => (hC B hB).2.1
  have hSeamBound : (cycleSeams G K).card ≤ W.card := by
    rw [hS]
    calc
      _ ≤ ∑ B ∈ W, (first B).card := card_biUnion_le
      _ = W.card := by
        rw [card_eq_sum_ones (s := W)]
        apply sum_congr rfl
        intro B hB
        simp [first,hFirst B hB]
  have hCycleLen : 4*W.card ≤ K.card := by
    change 4*W.card ≤ (W.biUnion id).card
    rw [card_biUnion hWD]
    calc
      _ = ∑ _ ∈ W, (4 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun B hB => (hC B hB).2.2.1
  have hSeamCount : 4*(cycleSeams G K).card ≤ (Uᶜ : Shore G).card := by omega
  have hSub (B : Edges G) (hB : B ∈ W) : O B ⊆ K \ cycleSeams G K :=
    fun f hf => hO.symm ▸ mem_biUnion.mpr ⟨B,hB,hf⟩
  refine ⟨filter_subset _ _,hK,hPaths,?_,?_,hCount,hSeamCount⟩
  · intro e he
    obtain ⟨B,hB,heB⟩ := mem_biUnion.mp (mem_filter.mp he).1
    have hEnds := G.maskVertices_edge (show e ∈ B from heB)
    exact G.joined_mono (hSub B hB) ((hOP B hB).2.2.1 _ _ hEnds.1 hEnds.2)
  · intro f hf
    obtain ⟨B,hB,hF⟩ := mem_biUnion.mp (hO ▸ hf)
    let s := B.min' (hFirst B hB)
    have hs : s ∈ B := min'_mem _ _
    have hsSeam : s ∈ cycleSeams G K := (hMemSeam B hB s hs).mpr rfl
    have hEnds := G.maskVertices_edge (show f ∈ O B from hF)
    obtain ⟨hPB,hMask,hJ,hSpan⟩ := hOP B hB
    have hJoin : G.joined (O B) (G.ends s).1 (G.ends s).2 :=
      hJ _ _ (G.maskVertices_edge hs).1 (G.maskVertices_edge hs).2
    have hRoute : G.path (K \ cycleSeams G K) (G.ends s).1 (G.ends s).2 = O B :=
      (G.path_eq_of_forest_extension hPB.1 hPaths.1 (hSub B hB) hJoin).symm.trans hSpan
    have hCov (x : V G) (hx : x ∈ G.maskVertices (O B)) :
        coveredByRoute G (K \ cycleSeams G K) s x := by
      by_cases hl : x = (G.ends s).1
      · exact Or.inl hl
      by_cases hr : x = (G.ends s).2
      · exact Or.inr (Or.inl hr)
      have hActive := G.activeVertices_eq_maskVertices (O B) (fun e he => G.forest_ends_ne hPB.1 he)
      have hX : x ∈ G.activeVertices (O B) := hActive.symm ▸ hx
      have hPos : 0 < G.degree (O B) x := (mem_filter.mp hX).2
      have hOne : G.degree (O B) x ≠ 1 := by
        intro he
        rw [← hSpan] at he
        rcases G.degree_one_of_path hPB.1 he with h | h
        · exact hl h
        · exact hr h
      have hMany : 1 < (G.cut (O B) {x}).card := by
        change 1 < G.degree (O B) x
        omega
      obtain ⟨e,f,he,hf,hne⟩ := one_lt_card_iff.mp hMany
      refine Or.inr (Or.inr ⟨e,f,hne,G.cut_mono (hSub B hB) _ he,G.cut_mono (hSub B hB) _ hf,?_,?_⟩)
      · exact hRoute.symm ▸ ((G.mem_cut_iff _ _ _).mp he).1
      · exact hRoute.symm ▸ ((G.mem_cut_iff _ _ _).mp hf).1
    exact ⟨s,hsSeam,hCov _ hEnds.1,hCov _ hEnds.2⟩

end WeightedECSS.Bank
