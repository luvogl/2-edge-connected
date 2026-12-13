module

public import Solution.Banks.PathParity
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! Orient quotient edges away from a chain end and propagate the connector option bits. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def edgePathRoot {A : Edges G} (hA : G.paths A) (e : E G) : V G :=
  G.pathRoot hA (G.ends e).1

@[expose] def edgeFromSide {A : Edges G} (hA : G.paths A) (e : E G) : Bool :=
  !decide (G.joined (A.erase e) (G.edgePathRoot hA e) (G.ends e).1)

@[expose] def edgeStart {A : Edges G} (hA : G.paths A) (e : E G) : V G :=
  (G.arcEnds (e,G.edgeFromSide hA e)).1

@[expose] def edgeFinish {A : Edges G} (hA : G.paths A) (e : E G) : V G :=
  (G.arcEnds (e,G.edgeFromSide hA e)).2

theorem edgeStart_finish_order {A : Edges G} (hA : G.paths A) (e : E G) :
    ((G.ends e).1 = G.edgeStart hA e ∧ (G.ends e).2 = G.edgeFinish hA e) ∨
    ((G.ends e).1 = G.edgeFinish hA e ∧ (G.ends e).2 = G.edgeStart hA e) := by
  cases h : G.edgeFromSide hA e <;> simp [edgeStart,edgeFinish,Graph.arcEnds,h]

theorem edgePathRoot_eq {A : Edges G} (hA : G.paths A) {e : E G} (he : e ∈ A) {v : V G}
    (hv : (G.ends e).1 = v ∨ (G.ends e).2 = v) :
    G.edgePathRoot hA e = G.pathRoot hA v := by
  rcases hv with h | h
  · rw [edgePathRoot,h]
  · rw [edgePathRoot,← h]
    exact G.pathRoot_eq hA (G.joined_of_mem he)

theorem edgeRoot_joined_start {A : Edges G} (hA : G.paths A) {e : E G} (he : e ∈ A) :
    G.joined (A.erase e) (G.edgePathRoot hA e) (G.edgeStart hA e) := by
  have hr : G.joined A (G.edgePathRoot hA e) (G.ends e).1 :=
    G.joined_symm ((G.mem_component_iff _ _ _).mp (G.pathRoot_mem hA _))
  by_cases hh : G.joined (A.erase e) (G.edgePathRoot hA e) (G.ends e).1
  · simpa only [edgeStart,edgeFromSide,hh,decide_true,Bool.not_true,Graph.arcEnds,Bool.false_eq_true,ite_false] using hh
  · have h := (G.root_side_of_edge he hr).resolve_left hh
    simpa only [edgeStart,edgeFromSide,hh,decide_false,Bool.not_false,Graph.arcEnds,ite_true,Prod.fst_swap] using h

theorem oriented_edge_path_step {A : Edges G} (hA : G.paths A) {e : E G} (he : e ∈ A) :
    e ∉ G.path A (G.edgePathRoot hA e) (G.edgeStart hA e) ∧
      G.path A (G.edgePathRoot hA e) (G.edgeFinish hA e) =
        insert e (G.path A (G.edgePathRoot hA e) (G.edgeStart hA e)) :=
  G.rooted_forest_path_step hA.1 he (G.edgeStart_finish_order hA e) (G.edgeRoot_joined_start hA he)

@[expose] def bankTransition (sign : E G → Bool → Bool) (e : E G) : Bool :=
  !(sign e false ^^ sign e true)

@[expose] def connectorChoice {A : Edges G} (hA : G.paths A) (sign : E G → Bool → Bool) (e : E G) : Bool :=
  G.pathParity A (G.bankTransition sign) (G.edgePathRoot hA e) (G.edgeStart hA e) ^^ sign e (G.edgeFromSide hA e)

theorem connector_choice_start {A : Edges G} (hA : G.paths A) (sign : E G → Bool → Bool) (e : E G) :
    (sign e (G.edgeFromSide hA e) ^^ G.connectorChoice hA sign e) =
      G.pathParity A (G.bankTransition sign) (G.edgePathRoot hA e) (G.edgeStart hA e) := by
  unfold connectorChoice
  have h (s p : Bool) : (s ^^ (p ^^ s)) = p := by cases s <;> cases p <;> rfl
  exact h _ _

theorem connector_choice_finish {A : Edges G} (hA : G.paths A) (sign : E G → Bool → Bool) {e : E G}
    (he : e ∈ A) :
    (sign e (!G.edgeFromSide hA e) ^^ G.connectorChoice hA sign e) =
      !G.pathParity A (G.bankTransition sign) (G.edgePathRoot hA e) (G.edgeFinish hA e) := by
  obtain ⟨hn,hStep⟩ := G.oriented_edge_path_step hA he
  rw [G.pathParity_step (G.bankTransition sign) hn hStep]
  have h (s : Bool → Bool) (side p : Bool) :
      (s (!side) ^^ (p ^^ s side)) = !(p ^^ !(s false ^^ s true)) := by
    cases side <;> cases p <;> simp only [Bool.not_true,Bool.not_false] <;>
      cases s false <;> cases s true <;> rfl
  exact h (sign e) (G.edgeFromSide hA e) _

end WeightedECSS.Graph
