module

public import Solution.Paths.ChainRankEncoding
import Solution.Graph.Connectivity
import Solution.Graph.PathComponents
import Solution.Graph.PathEncoding
import Solution.Machines.MaskMinimum

/-! List the terminal-to-terminal pieces, orienting each path from its least endpoint. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

private def pieceEndpoints (t : ℕ) (x : PathRoot) (u v : V x.1.1) : Prop :=
  u ∈ rootTerminals x ∧ v ∈ rootTerminals x ∧
    let i := rootTerminalRank x u
    let j := rootTerminalRank x v
    i < j ∧ i % t = 0 ∧ j = min (i+t) ((rootTerminals x).card-1)

private def componentList (t : ℕ) (x : PathRoot) : List (Edges x.1.1) :=
  ((List.finRange x.1.1.n).flatMap fun u =>
    ((List.finRange x.1.1.n).filter fun v => decide (pieceEndpoints t x u v)).map (x.1.1.path x.1.2 u))

private lemma componentList_mem (t : ℕ) (x : PathRoot) (D : Edges x.1.1) :
    D ∈ componentList t x ↔ D ∈ componentPieces x.1.1 x.1.2 (x.1.1.component x.1.2 x.2) (rootDistance x) t := by
  simp only [componentList,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,decide_eq_true_eq]
  unfold componentPieces
  constructor
  · rintro ⟨u,v,h,rfl⟩
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h.2.2⟩,rfl⟩
  · intro h
    obtain ⟨⟨u,v⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨hMem,hRank⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hMem
    exact ⟨u,v,⟨hu,hv,hRank⟩,he⟩

def chainList {G : Graph} (P : Edges G) (t : ℕ) : List (Edges G) :=
  (List.finRange G.n).flatMap fun r =>
    let x : PathRoot := ⟨⟨G,P⟩,r⟩
    if pathRootIsFirst x then componentList t x else []

private lemma component_has_edges_of_degree_one (G : Graph) {P : Edges G} {C : Shore G} (hC : C ∈ G.components P)
    {r : V G} (hr : r ∈ C) (hDegree : G.degree P r = 1) : (G.componentEdges P C).Nonempty := by
  have hpos : 0 < G.degree P r := hDegree.symm ▸ Nat.one_pos
  obtain ⟨e,he,h⟩ := incident_of_positive_degree G hpos
  exact ⟨e,(mem_componentEdges G).mpr ⟨he,h.elim (fun h => h.symm ▸ hr)
    (fun h => (componentEnds G hC he).mpr (h.symm ▸ hr))⟩⟩

theorem chainList_cover (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x) (P : Edges G) (hp : G.pathOutcome P)
    (t : ℕ) (ht : 0 < t) : G.chainCover P (chainList P t).toFinset t := by
  classical
  let ends (C : Shore G) := C ∩ degreeOne G P
  let F (C : Shore G) : Finset (Edges G) :=
    if h : (ends C).Nonempty then componentPieces G P C (fun v => (G.path P ((ends C).min' h) v).card) t else ∅
  have hF (C : Shore G) (hC : C ∈ G.components P) :
      (F C).biUnion id = G.componentEdges P C ∧
        (∀ D ∈ F C, ∃ u v, u ≠ v ∧ G.terminal u ∧ G.terminal v ∧ D = G.path P u v ∧
          ((univ : Shore G).filter (fun w => G.terminal w ∧ G.onPath P D w)).card ≤ t+1) ∧
        (∀ D ∈ F C, ∀ E ∈ F C, D ≠ E → Disjoint D E) ∧ (F C).card ≤ 1+(G.terminals C).card/t := by
    by_cases hn : (ends C).Nonempty
    · let r := (ends C).min' hn
      have hr := mem_inter.mp (min'_mem (ends C) hn)
      have hd : G.degree P r = 1 := (mem_filter.mp hr.2).2
      have hEdges := component_has_edges_of_degree_one G hC hr.1 hd
      obtain ⟨o,_,he⟩ := G.component_order_at_endpoint hp.2.2 hC hEdges hr.1 hd
      obtain ⟨D,hDu,hDp,hDd,hDc,hEq⟩ := component_chains G hp hC ht (fun _ => o)
      have heq : D = F C := by
        dsimp only [F]
        rw [hEq,dite_eq_left hEdges,dite_eq_left hn,he]
      exact heq ▸ ⟨hDu,hDp,hDd,hDc⟩
    · have he : G.componentEdges P C = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        intro h
        obtain ⟨u,hu,_,_,_,hd,_,_⟩ := component_is_path G hp.2.2 hC h
        exact hn ⟨u,mem_inter.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,hd⟩⟩⟩
      simp only [F,dite_eq_right hn,he,biUnion_empty,notMem_empty,IsEmpty.forall_iff,imp_true_iff,
        card_empty,Nat.zero_le,and_self]
  have hSet : (chainList P t).toFinset = (G.components P).biUnion F := by
    ext D
    simp only [List.mem_toFinset,chainList,List.mem_flatMap,List.mem_finRange,true_and,mem_biUnion]
    constructor
    · rintro ⟨r,hr⟩
      let y : PathRoot := ⟨⟨G,P⟩,r⟩
      let C := G.component P r
      by_cases h : pathRootIsFirst y
      · have hs : firstSelected (ends C) r := h
        have hne : (ends C).Nonempty := ⟨r,hs.1⟩
        have hMin : (ends C).min' hne = r :=
          le_antisymm (min'_le _ _ hs.1) (le_of_not_gt (fun hm => hs.2 ⟨_,min'_mem _ _,hm⟩))
        have hD := (componentList_mem t y D).mp (by simpa only [y,h,ite_true] using hr)
        refine ⟨C,(mem_components_iff G _ _).mpr ⟨r,rfl⟩,?_⟩
        dsimp only [F]
        rw [dite_eq_left hne,hMin]
        exact hD
      · simp only [y,h,ite_false,List.not_mem_nil] at hr
    · rintro ⟨C,hC,hD⟩
      by_cases h : (ends C).Nonempty
      · let r := (ends C).min' h
        have hMem := min'_mem (ends C) h
        have hrC := (mem_inter.mp hMem).1
        have hCeq := component_eq_of_mem G hC hrC
        let y : PathRoot := ⟨⟨G,P⟩,r⟩
        have hs : firstSelected (ends C) r :=
          ⟨hMem,fun ⟨u,hu,hlt⟩ => (not_lt_of_ge (min'_le _ _ hu)) hlt⟩
        have hFirst : pathRootIsFirst y := by
          change firstSelected (G.component P r ∩ degreeOne G P) r
          rw [hCeq]
          exact hs
        refine ⟨r,?_⟩
        have hm : D ∈ componentList t y := (componentList_mem t y D).mpr (by
          change D ∈ componentPieces G P (G.component P r) (fun v => (G.path P r v).card) t
          rw [hCeq]
          dsimp only [F] at hD
          rwa [dite_eq_left h] at hD)
        simpa only [y,hFirst,ite_true] using hm
      · simp only [F,dite_eq_right h,notMem_empty] at hD
  rw [hSet]
  exact chain_cover_from_components G K x hx ht F hF

private def endpointContext (x : PathRoot) : Word :=
  frameWord (pathRootWord x)
    (frameWord (setWord (rootTerminals x)) (wordBatch (List.ofFn fun v => List.replicate (rootTerminalRank x v) true)))

private def endpointData : WordQuery pathRootWord endpointContext :=
  (WordQuery.id pathRootWord).pair (pathRootTerminals.pair rootRanks)

private abbrev LeftVertex := (a : PathRoot) × V a.1.1
private abbrev BothVertices := (a : LeftVertex) × V a.1.1.1

private def leftWord (x : LeftVertex) : Word := frameWord (List.replicate x.2.val true) (endpointContext x.1)
private def bothWord (x : BothVertices) : Word := frameWord (List.replicate x.2.val true) (leftWord x.1)

private def endpointTest (t : ℕ) (ht : 0 < t) :
    WordQuery bothWord (fun x => [decide (pieceEndpoints t x.1.1 x.1.2 x.2)]) :=
  let fields := WordQuery.id bothWord
  let u := fields.right.left
  let v := fields.left
  let terms := fields.right.right.right.left
  let ranks := fields.right.right.right.right
  let first := u.batchLookup ranks
  let last := v.batchLookup ranks
  let multiple := first.natValue.dividesConst t ht
  let finish := ((first.unaryAdd (WordQuery.const bothWord (List.replicate t true))).natValue).minNat
    terms.unaryCountMask.unaryPred.natValue
  let accepted := (first.natValue.compareNat last.natValue).andBit (multiple.andBit (last.natValue.eqNat finish))
  ((u.maskBit terms).andBit ((v.maskBit terms).andBit accepted)).castOutput fun x => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rfl

private def endpointPath : WordQuery bothWord (fun x => setWord (x.1.1.1.1.path x.1.1.1.2 x.1.2 x.2)) :=
  let fields := WordQuery.id bothWord
  let mark := fields.right.right.left.right.left
  (fields.right.left.pair (fields.left.pair mark)).mapOutput Machine.pathMaskAt fun x =>
    Machine.runs_pathMaskAt x.1.1.1.1 x.1.1.1.2 x.1.2 x.2

private def endpointRecord (t : ℕ) (ht : 0 < t) : WordQuery bothWord (fun x =>
    if pieceEndpoints t x.1.1 x.1.2 x.2 then batchEntryWord (setWord (x.1.1.1.1.path x.1.1.1.2 x.1.2 x.2)) else []) :=
  ((endpointTest t ht).choose endpointPath.frame (WordQuery.const bothWord [])).castOutput fun x => by
    by_cases h : pieceEndpoints t x.1.1 x.1.2 x.2 <;> simp only [h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]

private def leftRow (t : ℕ) (ht : 0 < t) : WordQuery leftWord (fun x =>
    wordBatch (((List.finRange x.1.1.1.n).filter fun v => decide (pieceEndpoints t x.1 x.2 v)).map
      (fun v => setWord (x.1.1.1.path x.1.1.2 x.2 v)))) :=
  let size := (WordQuery.id leftWord).right.left.right.right.left
  (WordQuery.indexed (n := fun x : LeftVertex => x.1.1.1.n) (dataWord := leftWord)
    (entry := fun x v => if pieceEndpoints t x.1 x.2 v then batchEntryWord (setWord (x.1.1.1.path x.1.1.2 x.2 v)) else [])
    (size.pair (WordQuery.id leftWord)) (endpointRecord t ht)).castOutput fun x => by
    rw [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map]
    simp only [id_eq,wordBatch,List.flatMap_map]
    induction List.finRange x.1.1.1.n with
    | nil => rfl
    | cons v vs ih => by_cases h : pieceEndpoints t x.1 x.2 v <;> simp [h,ih]

private def rootRow (t : ℕ) (ht : 0 < t) : WordQuery pathRootWord (fun x => wordBatch ((componentList t x).map setWord)) :=
  let size := (WordQuery.id pathRootWord).right.right.left
  (WordQuery.indexed (n := fun x : PathRoot => x.1.1.n) (dataWord := endpointContext)
    (entry := fun x u => wordBatch (((List.finRange x.1.1.n).filter fun v => decide (pieceEndpoints t x u v)).map
      (fun v => setWord (x.1.1.path x.1.2 u v))))
    (size.pair endpointData) (leftRow t ht)).castOutput fun x => by
    simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq,componentList,wordBatch,
      List.map_flatMap,List.flatMap_assoc,Function.comp_def,List.map_map]

private def rootPieces (t : ℕ) (ht : 0 < t) : WordQuery pathRootWord (fun x =>
    wordBatch ((if pathRootIsFirst x then componentList t x else []).map setWord)) :=
  (pathRootFirst.choose (rootRow t ht) (WordQuery.const pathRootWord [])).castOutput fun x => by
    by_cases h : pathRootIsFirst x <;> simp [h,wordBatch]

private def chainQuery (t : ℕ) (ht : 0 < t) : WordQuery markedInput (fun a => wordBatch ((chainList a.2 t).map setWord)) :=
  (WordQuery.indexed (n := fun a : MarkedInput => a.1.n) (dataWord := pathRootContext)
    (entry := fun a r =>
      let x : PathRoot := ⟨a,r⟩
      wordBatch ((if pathRootIsFirst x then componentList t x else []).map setWord))
    (markedVertexWidth.pair readPathRootContext) (rootPieces t ht)).castOutput fun a => by
    simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq,chainList,wordBatch,
      List.map_flatMap,List.flatMap_assoc]

def Machine.pathChainList (t : ℕ) (ht : 0 < t) : Machine := (chainQuery t ht).machine

theorem Machine.runs_pathChainList (G : Graph) (P : Edges G) (t : ℕ) (ht : 0 < t) :
    (Machine.pathChainList t ht).runs (frameWord (graphWord G) (setWord P)) (wordBatch ((chainList P t).map setWord)) :=
  (chainQuery t ht).runs ⟨G,P⟩

end BoundedWeights
