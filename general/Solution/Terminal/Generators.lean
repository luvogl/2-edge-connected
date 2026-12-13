module

public import Solution.Terminal.Rows
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Combine the certificates for the individual demands into the
unrounded odd-row certificate. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph
variable (G : Graph)

theorem row_finset_sum {α : Type} (S : Finset α) (f : α → ℝ) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  change (Multiset.map f (S.toList : Multiset α)).sum = _
  rw [Finset.coe_toList]
  rfl

theorem row_sum_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → ℝ) :
    (((xs.flatMap g).map f).sum) = (xs.map (fun v => ((g v).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

@[expose] def penaltyRows (P : Penalty G) : List (OrdinaryRow G) :=
  P.coords.map OrdinaryRow.lower ++ P.cuts.map OrdinaryRow.cut

theorem penaltyRows_allowed (P : Penalty G) (hP : ∀ S ∈ P.cuts, G.proper S) :
    ∀ q ∈ G.penaltyRows P, G.allowed q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    trivial
  · obtain ⟨S,hS,rfl⟩ := List.mem_map.mp h
    exact hP S hS

theorem row_sum_penalty (P : Penalty G) (x : Point G) :
    (((G.penaltyRows P).map (G.rowSlack x)).sum) = G.evalPenalty P x := by
  simp only [penaltyRows,evalPenalty,List.map_append,List.sum_append,List.map_map,Function.comp_def,rowSlack]

theorem quarter_of_certified {T : Terminal G} (hT : G.terminalOK T) (hc : G.certified T)
    {U : Finset (Shore G)} {J : Edges G} (hi : G.rowIndex T U J) : G.quarter T U J := by
  classical
  have hex (v : Shore G) : ∃ rows : List (OrdinaryRow G),
      (∀ r ∈ rows, G.allowed r) ∧ (∀ x, (v ∈ U → (2:ℝ) * G.demandSlack T v x =
        (rows.map (G.rowSlack x)).sum)) := by
    by_cases hv : v ∈ U
    · obtain ⟨rows,hr,he⟩ := hc v (hi.1 hv)
      exact ⟨rows,hr,fun x _ => by simpa using he x⟩
    · exact ⟨[],by simp,fun _ h => (hv h).elim⟩
  choose rows hrows hsum using hex
  let B := G.cut T.labels (U.biUnion id)
  let core := U.toList.flatMap rows
  let extra := (B \ J).toList.map OrdinaryRow.lower ++
    (J.toList.map OrdinaryRow.upper) ++
    U.toList.flatMap (fun v => G.penaltyRows (T.penalty v))
  have hcore (q : OrdinaryRow G) (hq : q ∈ core) : G.allowed q := by
    obtain ⟨v,_,hq⟩ := List.mem_flatMap.mp hq
    exact hrows v q hq
  have hextra (q : OrdinaryRow G) (hq : q ∈ extra) : G.allowed q := by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
        trivial
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
        trivial
    · obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hq
      exact G.penaltyRows_allowed _ (hT.1 v (hi.1 (mem_toList.mp hv))).2.2 q hq
  refine ⟨core ++ extra ++ extra,fun q hq => ?_,fun x => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact (List.mem_append.mp hq).elim (hcore q) (hextra q)
    · exact hextra q hq
  · have hc' : ((core.map (G.rowSlack x)).sum) = ∑ v ∈ U, 2 * G.demandSlack T v x := by
      rw [row_sum_flatMap,row_finset_sum]
      exact sum_congr rfl fun v hv => (hsum v x hv).symm
    have he : ((extra.map (G.rowSlack x)).sum) =
        G.mass x (B \ J) + ((J.card : ℝ) - G.mass x J) + ∑ v ∈ U, G.evalPenalty (T.penalty v) x := by
      unfold extra
      rw [List.map_append,List.sum_append,List.map_append,List.sum_append,row_sum_flatMap,row_finset_sum]
      simp only [List.map_map,Function.comp_def,rowSlack,G.row_sum_penalty,row_finset_sum,
        sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mass]
    have hsplit : G.mass x (B \ J) + G.mass x J = G.mass x B := sum_sdiff hi.2.1
    have hdegree := G.sum_cut_blocks T.blocks T.labels hT.2.1 hT.2.2 U hi.1 x
    change _ = 2 * G.mass x (G.internal T.labels (U.biUnion id)) + G.mass x B at hdegree
    simp only [Nat.cast_ofNat,List.map_append,List.sum_append,hc',he,demandSlack,← mul_sum,
      sum_sub_distrib,sum_add_distrib,terminalLhs]
    change 4 * (G.mass x (G.internal T.labels (U.biUnion id)) + G.mass x (B \ J) +
        (∑ v ∈ U, G.evalPenalty (T.penalty v) x) -
        ((∑ v ∈ U, (T.demand v : ℝ)) - J.card)/2) = _
    linarith only [hsplit,hdegree]

end WeightedECSS.Graph
