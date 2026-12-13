module

public import Model
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic

/-! The ordinary and strengthened relaxations are closed subsets of the
finite-dimensional unit box, so a feasible objective minimum is attained. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

theorem continuous_z : Continuous (G.z : Point G → ℝ) := by
  unfold z spend
  fun_prop

theorem continuous_mass (A : Edges G) : Continuous (fun x : Point G => G.mass x A) := by
  unfold mass
  fun_prop

theorem continuous_dot (d : Guide G) : Continuous (G.dot d : Point G → ℝ) := by
  unfold dot
  fun_prop

private theorem continuous_list_sum {ι : Type} (s : List ι) (f : ι → Point G → ℝ)
    (h : ∀ i, Continuous (f i)) : Continuous (fun x : Point G => (s.map (fun i => f i x)).sum) := by
  induction s with
  | nil => exact continuous_const
  | cons a t ih => exact (h a).add ih

theorem continuous_evalPenalty (P : Penalty G) : Continuous (G.evalPenalty P : Point G → ℝ) := by
  unfold evalPenalty
  refine (G.continuous_list_sum P.coords (fun e x => x e) continuous_apply).add ?_
  exact G.continuous_list_sum P.cuts (fun S x => G.mass x (G.cut univ S) - 2)
    (fun S => (G.continuous_mass _).sub continuous_const)

theorem continuous_terminalLhs (T : Terminal G) (U : Finset (Shore G)) (J : Edges G) :
    Continuous (G.terminalLhs T U J : Point G → ℝ) := by
  have hsum : Continuous (fun x : Point G => ∑ v ∈ U, G.evalPenalty (T.penalty v) x) :=
    continuous_finsetSum _ (fun i _ => G.continuous_evalPenalty (T.penalty i))
  exact ((G.continuous_mass _).add (G.continuous_mass _)).add hsum

theorem isClosed_ordinary : IsClosed {x : Point G | G.ordinary x} := by
  simp only [ordinary,boxed,Set.ofPred_and,Set.ofPred_forall]
  refine ((isClosed_iInter fun e => ?_).inter (isClosed_iInter fun S => isClosed_iInter fun _ => ?_)).inter
    (isClosed_iInter fun e => isClosed_iInter fun _ => ?_)
  · exact isClosed_Icc.preimage (continuous_apply e)
  · exact isClosed_le continuous_const (G.continuous_mass _)
  · exact isClosed_eq (continuous_apply e) continuous_const

theorem isClosed_thinFeasible (tol : ℚ) : IsClosed {x : Point G | G.thinFeasible tol x} := by
  simp only [thinFeasible,Set.ofPred_forall]
  refine isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun U => isClosed_iInter fun _ => ?_
  unfold thinRow
  exact isClosed_le continuous_const G.continuous_z

private theorem isClosed_terminalRow (T : Terminal G) (U : Finset (Shore G)) (J : Edges G) :
    IsClosed {x : Point G | G.terminalRow T U J x} :=
  isClosed_le continuous_const (G.continuous_terminalLhs _ _ _)

private theorem isClosed_priceRow (q : ℝ) (L : ℕ) (d : Guide G) (H : Edges G) :
    IsClosed {x : Point G | G.priceRow q L d H x} := by
  unfold priceRow
  exact isClosed_le continuous_const
    (((G.continuous_dot d).add continuous_const).add
      (continuous_const.mul ((G.continuous_dot d).sub continuous_const)))

theorem isClosed_diamond (M : Machine) : IsClosed {x : Point G | G.diamond M x} := by
  simp only [diamond,Set.ofPred_and,Set.ofPred_forall]
  refine (G.isClosed_ordinary).inter ((G.isClosed_thinFeasible kappa).inter ?_)
  refine isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_iInter fun p =>
    isClosed_iInter fun _ => ?_
  refine (isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun U =>
    isClosed_iInter fun J => isClosed_iInter fun _ => G.isClosed_terminalRow T U J).inter ?_
  exact isClosed_iInter fun _ => isClosed_iInter fun H => isClosed_iInter fun _ =>
    G.isClosed_priceRow qGrid largeL (G.upper d p) H

theorem compact_objective (p : Point G → Prop) (hclosed : IsClosed {x | p x})
    (hbox : ∀ x, p x → G.boxed x) : IsCompact {v : ℝ | ∃ x, p x ∧ v = G.z x} := by
  let B : Set (Point G) := Set.Icc 0 1
  have hsub : {x | p x} ⊆ B := fun x hx =>
    ⟨fun e => ((hbox x hx).1 e).1,fun e => ((hbox x hx).1 e).2⟩
  have hc : IsCompact {x | p x} := isCompact_Icc.of_isClosed_subset hclosed hsub
  have he : {v : ℝ | ∃ x, p x ∧ v = G.z x} = G.z '' {x | p x} := by
    ext v
    exact ⟨fun ⟨x,hx,hv⟩ => ⟨x,hx,hv.symm⟩,fun ⟨x,hx,hv⟩ => ⟨x,hx,hv.symm⟩⟩
  rw [he]
  exact hc.image G.continuous_z

theorem objective_minimum (p : Point G → Prop) (hclosed : IsClosed {x | p x})
    (hbox : ∀ x, p x → G.boxed x) (h : ∃ x, p x) :
    IsLeast {v : ℝ | ∃ x, p x ∧ v = G.z x} (sInf {v : ℝ | ∃ x, p x ∧ v = G.z x}) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz⟩ := (G.compact_objective p hclosed hbox).exists_isLeast ⟨G.z x,x,hx,rfl⟩
  rw [hz.csInf_eq]
  exact hz

end WeightedECSS.Graph
