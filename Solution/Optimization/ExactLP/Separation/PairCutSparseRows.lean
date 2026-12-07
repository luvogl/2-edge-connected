module

public import Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetCutDual
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.BoxedLPCapacityRows
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Sparse descriptors for terminal, contraction, and path-gap rows -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def scopedAddress {A : Type*} [BEq A] (order : List A) : Option A → ℕ
  | none => order.length
  | some a => order.idxOf a

private def scopedProjection {A : Type*} (G : Instance) (embed : A → PairCutVariable G) :
    Option A → PairCutLinear G
  | none => 0
  | some a => LinearMap.proj (embed a)

private def pathVariable (G : Instance) (e : GadgetPathEdge G) : PairCutVariable G :=
  .inr (.inl e)

private structure PairCutSparseTerms (G : Instance) where
  rhs : ℚ
  vertexPositive : Option G.GadgetVertex := none
  vertexNegative : Option G.GadgetVertex := none
  pathPositive : Option (GadgetPathEdge G) := none
  pathNegative : Option (GadgetPathEdge G) := none

private def pairCutSparseLinear (G : Instance) (a : PairCutSparseTerms G) : PairCutLinear G :=
  (scopedProjection G Sum.inl a.vertexPositive - scopedProjection G Sum.inl a.vertexNegative) +
    (scopedProjection G (pathVariable G) a.pathPositive - scopedProjection G (pathVariable G) a.pathNegative)

private def pairCutSparseAddresses (G : Instance) (a : PairCutSparseTerms G) : PairCutSparseAddresses :=
  ⟨a.rhs, scopedAddress (pairCutVertices G) a.vertexPositive,
    scopedAddress (pairCutVertices G) a.vertexNegative,
    scopedAddress (pairCutPaths G) a.pathPositive, scopedAddress (pairCutPaths G) a.pathNegative⟩

private theorem scoped_projection_basis {A : Type*} [BEq A] [LawfulBEq A]
    (G : Instance) (embed : A → PairCutVariable G) (hinj : Function.Injective embed)
    (order : List A) (hOrder : order.Nodup) (hFull : ∀ a, a ∈ order) (i : Fin order.length)
    (o : Option A) :
    scopedProjection G embed o (Pi.single (embed order[i.val]) (1 : ℚ)) =
      addressCoefficient i.val (scopedAddress order o) := by
  cases o with
  | none =>
    simp [scopedProjection, scopedAddress, addressCoefficient, i.isLt.ne]
  | some a =>
    have hIdx := List.idxOf_lt_length_of_mem (hFull a)
    have hAt : order[order.idxOf a]'hIdx = a := List.getElem_idxOf hIdx
    have hEq : embed a = embed order[i.val] ↔ i.val = order.idxOf a := by
      constructor
      · intro h
        rw [hinj h, hOrder.idxOf_getElem]
      · intro h
        have he : order[i.val] = order[order.idxOf a]'hIdx := hOrder.getElem_inj_iff.mpr h
        exact congrArg embed (hAt.symm.trans he.symm)
    change (Pi.single (embed order[i.val]) (1 : ℚ) : PairCutVariable G → ℚ) (embed a) =
      addressCoefficient i.val (order.idxOf a)
    unfold addressCoefficient
    by_cases h : embed a = embed order[i.val]
    · rw [h, Pi.single_eq_same, ite_eq_left (hEq.mp h)]
    · rw [Pi.single_eq_of_ne h, ite_eq_right (fun he => h (hEq.mpr he))]

private theorem scoped_projection_zero {A : Type*} (G : Instance) (embed : A → PairCutVariable G)
    (c : PairCutVariable G) (hc : ∀ a, embed a ≠ c) (o : Option A) :
    scopedProjection G embed o (Pi.single c (1 : ℚ)) = 0 := by
  cases o with
  | none => rfl
  | some a => exact Pi.single_eq_of_ne (hc a) 1

private theorem pair_cut_sparse_coefficients_in_order (G : Instance) (a : PairCutSparseTerms G) :
    (pairCutColumnOrder G).map (fun c => pairCutSparseLinear G a (Pi.single c 1)) =
      (pairCutSparseListedRow G (pairCutSparseAddresses G a)).2 := by
  let coeff := fun c : PairCutVariable G => pairCutSparseLinear G a (Pi.single c 1)
  let verts := pairCutVertices G
  let paths := pairCutPaths G
  let mu := slackLPRowOrder G
  have hV : (verts.map (fun v => coeff (.inl v))) =
      differenceCoefficients verts.length (scopedAddress verts a.vertexPositive)
        (scopedAddress verts a.vertexNegative) := by
    refine (List.ofFn_getElem_eq_map verts _).symm.trans ?_
    apply congrArg List.ofFn
    funext i
    have hv := scoped_projection_basis G (Sum.inl : G.GadgetVertex → PairCutVariable G)
      Sum.inl_injective verts (pair_cut_vertices_nodup G) (pair_cut_vertices_complete G) i
    have hp := scoped_projection_zero G (pathVariable G) (.inl verts[i.val]) (fun e h => by cases h)
    simp only [coeff, pairCutSparseLinear, LinearMap.add_apply, LinearMap.sub_apply, hv, hp, sub_self, add_zero]
  have hP : (paths.map (fun e => coeff (pathVariable G e))) =
      differenceCoefficients paths.length (scopedAddress paths a.pathPositive)
        (scopedAddress paths a.pathNegative) := by
    refine (List.ofFn_getElem_eq_map paths _).symm.trans ?_
    apply congrArg List.ofFn
    funext i
    have hp := scoped_projection_basis G (pathVariable G) (Sum.inr_injective.comp Sum.inl_injective)
      paths (nodup_list_both_orientations (List.nodup_finRange _)) (pair_cut_paths_complete G) i
    have hv := scoped_projection_zero G (Sum.inl : G.GadgetVertex → PairCutVariable G)
      (pathVariable G paths[i.val]) (fun v h => by cases h)
    simp only [coeff, pairCutSparseLinear, LinearMap.add_apply, LinearMap.sub_apply, hv, hp, sub_self, zero_add]
  have hM (r : BoxedSlackRow G) : coeff (.inr (.inr r)) = 0 := by
    have hv := scoped_projection_zero G (Sum.inl : G.GadgetVertex → PairCutVariable G)
      (.inr (.inr r)) (fun v h => by cases h)
    have hp := scoped_projection_zero G (pathVariable G)
      (.inr (.inr r)) (fun e h => by cases h)
    simp only [coeff, pairCutSparseLinear, LinearMap.add_apply, LinearMap.sub_apply, hv, hp, sub_self, zero_add]
  simp only [pairCutColumnOrder, List.map_append, List.map_map, Function.comp_def]
  change verts.map (fun v => coeff (.inl v)) ++
      (paths.map (fun e => coeff (pathVariable G e)) ++ mu.map (fun r => coeff (.inr (.inr r)))) = _
  rw [hV, hP]
  simp only [hM, List.map_const', pairCutSparseListedRow, pairCutSparseAddresses, verts, paths, mu]

private theorem pair_cut_sparse_terms_machine_computes (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (r : PairCutRow G) (a : PairCutSparseTerms G)
    (h : pairCutRowData G x s t r = (a.rhs, pairCutSparseLinear G a)) :
    pairCutSparseRowMachine.computes (pairCutSparseFieldsWord G (pairCutSparseAddresses G a))
      (encodeListedLPRow (pairCutListedRow G x s t r)) := by
  unfold pairCutListedRow
  rw [h]
  change pairCutSparseRowMachine.computes _ (encodeListedLPRow
    (a.rhs, (pairCutColumnOrder G).map fun c => pairCutSparseLinear G a (Pi.single c 1)))
  rw [pair_cut_sparse_coefficients_in_order]
  exact pair_cut_sparse_row_machine_computes G (pairCutSparseAddresses G a)

private def sourceSparseTerms (G : Instance) (s : G.GadgetVertex) : PairCutSparseTerms G :=
  { rhs := 1, vertexPositive := some s }

private def sinkSparseTerms (G : Instance) (t : G.GadgetVertex) : PairCutSparseTerms G :=
  { rhs := 0, vertexNegative := some t }

private def contractionSparseTerms (G : Instance) (B : Finset G.GadgetVertex) (u v : G.GadgetVertex) :
    PairCutSparseTerms G :=
  if u ∈ B ∧ v ∈ B then { rhs := 0, vertexPositive := some u, vertexNegative := some v }
  else { rhs := 0 }

private def pathGapSparseTerms (G : Instance) (e : GadgetPathEdge G) (negative : Bool) :
    PairCutSparseTerms G :=
  let tail : G.GadgetVertex := if e.2 then .inr e.1 else .inl (G.link e.1).1
  let head : G.GadgetVertex := if e.2 then .inl (G.link e.1).2 else .inr e.1
  { rhs := 0
    vertexPositive := some (if negative then tail else head)
    vertexNegative := some (if negative then head else tail)
    pathPositive := some e }

private theorem pair_cut_source_row_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex) :
    pairCutSparseRowMachine.computes (pairCutSparseFieldsWord G (pairCutSparseAddresses G (sourceSparseTerms G s)))
      (encodeListedLPRow (pairCutListedRow G x s t .source)) :=
  pair_cut_sparse_terms_machine_computes G x s t .source _ (by
    simp [pairCutRowData, sourceSparseTerms, pairCutSparseLinear, scopedProjection, pairCutVertexLinear])

private theorem pair_cut_sink_row_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex) :
    pairCutSparseRowMachine.computes (pairCutSparseFieldsWord G (pairCutSparseAddresses G (sinkSparseTerms G t)))
      (encodeListedLPRow (pairCutListedRow G x s t .sink)) :=
  pair_cut_sparse_terms_machine_computes G x s t .sink _ (by
    simp [pairCutRowData, sinkSparseTerms, pairCutSparseLinear, scopedProjection, pairCutVertexLinear])

private theorem pair_cut_contraction_row_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (B : Finset G.GadgetVertex) (u v : G.GadgetVertex) :
    pairCutSparseRowMachine.computes
      (pairCutSparseFieldsWord G (pairCutSparseAddresses G (contractionSparseTerms G B u v)))
      (encodeListedLPRow (pairCutListedRow G x s t (.contraction B u v))) :=
  pair_cut_sparse_terms_machine_computes G x s t (.contraction B u v) _ (by
    by_cases h : u ∈ B ∧ v ∈ B <;>
      simp [pairCutRowData, contractionSparseTerms, h, pairCutSparseLinear, scopedProjection, pairCutVertexLinear])

private theorem pair_cut_path_gap_row_machine_computes (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (e : GadgetPathEdge G) (negative : Bool) :
    pairCutSparseRowMachine.computes
      (pairCutSparseFieldsWord G (pairCutSparseAddresses G (pathGapSparseTerms G e negative)))
      (encodeListedLPRow (pairCutListedRow G x s t (.pathGap e negative))) := by
  apply pair_cut_sparse_terms_machine_computes G x s t
  rw [Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  apply LinearMap.ext
  intro X
  rcases e with ⟨e, b⟩
  cases b <;> cases negative <;>
    simp only [pathGapSparseTerms, pairCutRowData, pairCutSparseLinear, scopedProjection, pairCutSign,
      pairCutGapLinear, pairCutVertexLinear, pairCutPathLinear, pathVariable, Bool.false_eq_true, ite_false,
      ite_true, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, sub_zero,
      LinearMap.proj_apply] <;> ring

end BoundedWeights.ExactLP
