module

public import Model
public import Solution.Paths.Ports
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Paths.LayerStates
import Solution.Paths.TerminalLinks

/-! Split a directed load by its neighboring free component. -/

public section
noncomputable section
open Finset hiding expect
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

variable (G : Graph)

@[expose] def nearEndpoint (d : Bool) (a : Arc G) : V G :=
  if d then (G.arcEnds a).1 else (G.arcEnds a).2

@[expose] def remoteEndpoint (d : Bool) (a : Arc G) : V G := nearEndpoint G (!d) a

lemma arc_component_distinct (d : Bool) (a : Arc G) (ha : a.1 ∈ G.terminalLinks) :
    G.comp (nearEndpoint G d a) ≠ G.comp (remoteEndpoint G d a) := by
  obtain ⟨e,b⟩ := a
  have hno : ¬ G.joined G.free (G.ends e).1 (G.ends e).2 := by
    have he := ((terminalLinks_spec G).mp ha).1
    classical
    exact (mem_filter.mp he).2
  have hn : G.comp (G.ends e).1 ≠ G.comp (G.ends e).2 := fun h =>
    hno ((component_eq_iff G _ _ _).mp (congrArg Subtype.val h))
  cases d <;> cases b
  · simpa [nearEndpoint, remoteEndpoint, arcEnds] using Ne.symm hn
  · simpa [nearEndpoint, remoteEndpoint, arcEnds] using hn
  · simpa [nearEndpoint, remoteEndpoint, arcEnds] using hn
  · simpa [nearEndpoint, remoteEndpoint, arcEnds] using Ne.symm hn

@[expose] def componentArcs (i : FreeComponent G) (d : Bool) : Arcs G := by
  classical
  exact univ.filter fun a => a.1 ∈ G.terminalLinks ∧ G.comp (nearEndpoint G d a) = i

lemma mem_componentArcs {i : FreeComponent G} {d : Bool} {a : Arc G} :
    a ∈ componentArcs G i d ↔ a.1 ∈ G.terminalLinks ∧ G.comp (nearEndpoint G d a) = i := by
  classical
  simp [componentArcs]

def neighborArcs (i j : FreeComponent G) (d : Bool) : Arcs G := by
  classical
  exact (componentArcs G i d).filter fun a => G.comp (remoteEndpoint G d a) = j

lemma mem_neighborArcs {i j : FreeComponent G} {d : Bool} {a : Arc G} :
    a ∈ neighborArcs G i j d ↔ a.1 ∈ G.terminalLinks ∧
      G.comp (nearEndpoint G d a) = i ∧ G.comp (remoteEndpoint G d a) = j := by
  classical
  simp only [neighborArcs, mem_filter, mem_componentArcs, and_assoc]

lemma neighborArcs_self (i : FreeComponent G) (d : Bool) : neighborArcs G i i d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hlink, h₁, h₂⟩ := (mem_neighborArcs G).mp ha
  exact arc_component_distinct G d a hlink (h₁.trans h₂.symm)

lemma card_neighborArcs (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (i j : FreeComponent G) (d : Bool) (hij : i ≠ j) : (neighborArcs G i j d).card ≤ 8 := by
  classical
  let X := G.terminalLinks.filter (fun e => ((G.ends e).1 ∈ i.val ∧ (G.ends e).2 ∈ j.val) ∨
    ((G.ends e).2 ∈ i.val ∧ (G.ends e).1 ∈ j.val))
  have hm : (↑(neighborArcs G i j d) : Set (Arc G)).MapsTo Prod.fst (↑X : Set (E G)) := by
    rintro ⟨e,b⟩ he
    obtain ⟨ht,h₁,h₂⟩ := (mem_neighborArcs G).mp he
    have hp := (vertex_mem_freeComponent G _ _).mpr h₁
    have hq := (vertex_mem_freeComponent G _ _).mpr h₂
    apply mem_filter.mpr
    refine ⟨ht,?_⟩
    cases d <;> cases b <;> simp [nearEndpoint, remoteEndpoint, arcEnds] at hp hq
    · exact Or.inr ⟨hp,hq⟩
    · exact Or.inl ⟨hp,hq⟩
    · exact Or.inl ⟨hp,hq⟩
    · exact Or.inr ⟨hp,hq⟩
  have hinj : (↑(neighborArcs G i j d) : Set (Arc G)).InjOn Prod.fst := by
    rintro ⟨e,b⟩ he ⟨f,c⟩ hf heq
    change e = f at heq
    subst f
    obtain ⟨_,he₁,he₂⟩ := (mem_neighborArcs G).mp he
    obtain ⟨_,hf₁,hf₂⟩ := (mem_neighborArcs G).mp hf
    cases d <;> cases b <;> cases c
    all_goals first | rfl | (exfalso; apply hij; simpa [nearEndpoint, remoteEndpoint, arcEnds] using he₁.symm.trans hf₂)
  have hb := (terminal_links G K x hx).2.2.2 i.val i.property j.val j.property (fun h => hij (Subtype.ext h))
  exact (card_le_card_of_injOn Prod.fst hm hinj).trans hb

private lemma nextLayer_injective {l : ℕ} : Function.Injective (@nextLayer l) := by
  intro a b h
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have he := congrArg Fin.val h
  rw [nextLayer_val, nextLayer_val] at he
  split at he <;> split at he <;> omega

private def layersCompatible {l : ℕ} (d : Bool) (p q : Fin l) : Prop :=
  if d then q = nextLayer p else p = nextLayer q

private lemma compatible_iff {l : ℕ} (d : Bool) (p : Fin l) :
    ∃ q : Fin l, ∀ r, layersCompatible d p r ↔ r = q := by
  cases d
  · have hs : Function.Surjective (@nextLayer l) := Finite.injective_iff_surjective.mp nextLayer_injective
    obtain ⟨q,hq⟩ := hs p
    refine ⟨q,fun r => ?_⟩
    simp only [layersCompatible, Bool.false_eq_true, ite_false]
    exact ⟨fun hr => nextLayer_injective (hr.symm.trans hq.symm), fun hr => hr.symm ▸ hq.symm⟩
  · exact ⟨nextLayer p, fun _ => Iff.rfl⟩

/-- One arc's weight, written as a function of the states of its local and remote components. -/
def localArcWeight {l : ℕ} (x : Point G) (d : Bool) (a : Arc G) (p q : Fin l × Bool) : ℝ := by
  classical
  exact if layersCompatible d p.1 q.1 then 2*(l : ℝ)*x a.1 * portValue G (nearEndpoint G d a) d p.2 *
    portValue G (remoteEndpoint G d a) (!d) q.2 else 0

lemma localArcWeight_eq {l : ℕ} (x : Point G) (d : Bool) (a : Arc G) (ha : a.1 ∈ G.terminalLinks)
    (s : G.levelState l) : localArcWeight G x d a (s (G.comp (nearEndpoint G d a)))
      (s (G.comp (remoteEndpoint G d a))) = G.y s x a := by
  classical
  cases d
  · simp only [localArcWeight, layersCompatible, Bool.false_eq_true, Bool.not_false, nearEndpoint, remoteEndpoint,
      ite_false, ite_true, Fin.ext_iff, nextLayer, y, ha, true_and, portValue_eq]
    split <;> ring
  · simp only [localArcWeight, layersCompatible, ite_true, Bool.not_true, Bool.false_eq_true, nearEndpoint,
      remoteEndpoint, ite_false, Fin.ext_iff, nextLayer, y, ha, true_and, portValue_eq]

lemma localArcWeight_bounds {l : ℕ} (x : Point G) (d : Bool) (a : Arc G) (hx : 0 ≤ x a.1)
    (p q : Fin l × Bool) : 0 ≤ localArcWeight G x d a p q ∧ localArcWeight G x d a p q ≤ 2*(l : ℝ)*x a.1 := by
  classical
  have hc : 0 ≤ 2*(l : ℝ)*x a.1 := by positivity
  obtain ⟨hu,hu'⟩ := portValue_nonneg_le_one G (nearEndpoint G d a) d p.2
  obtain ⟨hv,hv'⟩ := portValue_nonneg_le_one G (remoteEndpoint G d a) (!d) q.2
  unfold localArcWeight
  split
  · exact ⟨mul_nonneg (mul_nonneg hc hu) hv,
      (mul_le_of_le_one_right (mul_nonneg hc hu) hv').trans (mul_le_of_le_one_right hc hu')⟩
  · exact ⟨le_rfl,hc⟩

lemma localArcWeight_sum {l : ℕ} (x : Point G) (d : Bool) (a : Arc G) (p : Fin l × Bool) :
    (∑ q, localArcWeight G x d a p q) = 2*(l : ℝ)* (x a.1 * portValue G (nearEndpoint G d a) d p.2) := by
  classical
  obtain ⟨q,hq⟩ := compatible_iff d p.1
  let z : ℝ := 2*(l : ℝ)*x a.1*portValue G (nearEndpoint G d a) d p.2
  calc
    _ = ∑ j : Fin l, if j=q then z else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro t _
      rw [Fintype.sum_bool]
      unfold localArcWeight
      simp only [hq]
      by_cases h : t = q
      · simp only [h, ite_true]
        rw [← mul_add, portValue_sum, mul_one]
      · simp [h]
    _ = _ := by simp [z, mul_assoc]

lemma sum_neighborArcs {M : Type} [AddCommMonoid M] (i : FreeComponent G) (d : Bool) (f : Arc G → M) :
    (∑ j : FreeComponent G, ∑ a ∈ neighborArcs G i j d, f a) = ∑ a ∈ componentArcs G i d, f a := by
  classical
  exact sum_fiberwise _ (fun a => G.comp (remoteEndpoint G d a)) f

end BoundedWeights
