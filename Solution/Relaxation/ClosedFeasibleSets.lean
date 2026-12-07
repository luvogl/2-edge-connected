module

public import Model
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Solution.Graph.DegreeAccounting

/-! The cut, half-CG, and thin-price feasible sets are closed and ignore free coordinates. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma continuous_spend (A : Edges G) : Continuous (fun x : Point G => G.spend x A) := by
  unfold spend
  fun_prop

lemma isClosed_cutFeasible : IsClosed {x : Point G | G.cutFeasible x} := by
  simp only [cutFeasible,Set.ofPred_forall]
  exact isClosed_iInter fun r => isClosed_iInter fun _ => by
    unfold rowHolds
    exact isClosed_le continuous_const (by fun_prop)

lemma isClosed_half : IsClosed {x : Point G | G.half x} := by
  simp only [half,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_cutFeasible G).inter (isClosed_iInter fun D => isClosed_iInter fun _ => ?_)
  exact isClosed_le continuous_const (by fun_prop)

lemma isClosed_thinFeasible (K : ℚ) : IsClosed {x : Point G | G.thinFeasible K x} := by
  simp only [thinFeasible,Set.ofPred_forall]
  refine isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun U => isClosed_iInter fun _ => ?_
  unfold thinRow
  exact isClosed_le continuous_const (continuous_spend G _)

def zeroFreeCoordinates (x : Point G) : Point G := fun e => if e ∈ G.links then x e else 0

lemma zeroFreeCoordinates_of_link (x : Point G) {e : E G} (he : e ∈ G.links) :
    G.zeroFreeCoordinates x e = x e := by simp [zeroFreeCoordinates,he]

lemma zeroFreeCoordinates_cutFeasible {x : Point G} (hx : G.cutFeasible x) :
    G.cutFeasible (G.zeroFreeCoordinates x) := by
  intro r hr
  have h := hx r hr
  unfold rowHolds at h ⊢
  refine h.trans_eq (sum_congr rfl (fun e he => ?_))
  rw [zeroFreeCoordinates_of_link G x he]

lemma zeroFreeCoordinates_half {x : Point G} (hx : G.half x) : G.half (G.zeroFreeCoordinates x) := by
  refine ⟨zeroFreeCoordinates_cutFeasible G hx.1,fun D hD => ?_⟩
  refine (hx.2 D hD).trans_eq (sum_congr rfl (fun e he => ?_))
  rw [zeroFreeCoordinates_of_link G x he]

lemma spend_zeroFreeCoordinates (x : Point G) {A : Edges G} (hA : A ⊆ G.links) :
    G.spend (G.zeroFreeCoordinates x) A = G.spend x A :=
  sum_congr rfl fun e he => by rw [zeroFreeCoordinates_of_link G x (hA he)]

lemma zeroFreeCoordinates_thinFeasible {K : ℚ} {x : Point G} (hx : G.thinFeasible K x) :
    G.thinFeasible K (G.zeroFreeCoordinates x) := by
  intro T hT r U hU
  unfold thinRow
  rw [spend_zeroFreeCoordinates G x sdiff_subset]
  exact hx T hT r U hU

lemma zeroFreeCoordinates_box {x : Point G} (hx : G.cutFeasible x) :
    G.zeroFreeCoordinates x ∈ Set.Icc (0 : Point G) 1 := by
  constructor
  · intro e
    by_cases he : e ∈ G.links
    · simpa [zeroFreeCoordinates,he] using (cut_box G hx he).1
    · simp [zeroFreeCoordinates,he]
  · intro e
    by_cases he : e ∈ G.links
    · simpa [zeroFreeCoordinates,he] using (cut_box G hx he).2
    · simp [zeroFreeCoordinates,he]

end BoundedWeights.Graph
