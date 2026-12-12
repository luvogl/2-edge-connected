module

public import Solution.Graph.ComponentRanks
import Solution.Paths.ThreeWiseExistence

/-! Use a fixed table of quadratic assignments when the component count is bounded. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

private def labelGraph (k : ℕ) : Graph where
  n := k
  m := 0
  ends e := e.elim0
  c e := e.elim0
  nonneg e := e.elim0

private lemma labelGraph_k (k : ℕ) : (labelGraph k).k = k := by
  have hComponent (v : V (labelGraph k)) : (labelGraph k).component (labelGraph k).free v = {v} := by
    have hFree : (labelGraph k).free = ∅ := by
      ext e
      exact Fin.elim0 e
    ext u
    rw [mem_singleton,mem_component_iff,hFree]
    by_cases h : u = v
    · subst u
      exact ⟨fun _ => rfl, fun _ => joined_refl _ _ _⟩
    · refine iff_of_false (fun hu => h ?_) h
      have hCut : (labelGraph k).cut ∅ {v} = ∅ := by simp [Graph.cut]
      exact mem_singleton.mp (((joined_iff _ _ _ _).mp hu {v} hCut).mp (mem_singleton_self _))
  unfold Graph.k Graph.components
  change ((univ : Finset (V (labelGraph k))).image ((labelGraph k).component (labelGraph k).free)).card = k
  have he : (labelGraph k).component (labelGraph k).free = fun v : V (labelGraph k) => {v} := funext hComponent
  rw [he]
  rw [card_image_of_injective _ (fun _ _ h => (singleton_inj.mp h))]
  exact card_univ.trans (Fintype.card_fin k)

private def templateStateEquiv (G : Graph) : FreeComponent G ≃ FreeComponent (labelGraph G.k) :=
  G.componentRanks.trans ((labelGraph G.k).componentRanks.trans (finCongr (labelGraph_k G.k))).symm

private theorem admissible_reindex (G H : Graph) {l : ℕ} (e : FreeComponent G ≃ FreeComponent H)
    (S : List (H.levelState l)) (h : H.admissible (S.map fun s => (s,1/(S.length : ℝ)))) :
    let W := S.map (fun s => s ∘ e)
    G.admissible (W.map fun s => (s,1/(W.length : ℝ))) := by
  classical
  let f (s : H.levelState l) : G.levelState l := s ∘ e
  let W := S.map f
  have hlen : W.length = S.length := List.length_map f
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact one_div_nonneg.mpr (by positivity)
  · change ((W.map fun s => (s,1/(W.length : ℝ))).map Prod.snd).sum = 1
    rw [hlen]
    simpa only [W,List.map_map,Function.comp_def] using h.2.1
  · intro A hA z
    let B := A.map e.toEmbedding
    let z' := z ∘ e.symm
    have hB : B.card ≤ 3 := (card_map _).trans_le hA
    have hh := h.2.2 B hB z'
    have hform (s : H.levelState l) : (∀ a ∈ A, (s ∘ e) a = z a) ↔ ∀ b ∈ B, s b = z' b := by
      constructor
      · intro q b hb
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
        change s (e a) = z (e.symm (e a))
        rw [e.symm_apply_apply]
        exact q a ha
      · intro q a ha
        have hq := q (e a) (mem_map.mpr ⟨a,ha,rfl⟩)
        change s (e a) = z (e.symm (e a)) at hq
        rw [e.symm_apply_apply] at hq
        exact hq
    have hp : (fun s : H.levelState l => decide (∀ a ∈ A, (s ∘ e) a = z a)) =
        fun s => decide (∀ b ∈ B, s b = z' b) := funext (fun s => decide_eq_decide.mpr (hform s))
    change ((((W.map fun s => (s,1/(W.length : ℝ))).filter
      fun a => ∀ i ∈ A, a.1 i = z i).map Prod.snd).sum = _)
    rw [hlen]
    simp only [List.map_map,List.filter_map,Function.comp_def] at hh ⊢
    have hFilter : W.filter (fun s => decide (∀ i ∈ A, s i = z i)) =
        (S.filter (fun s => decide (∀ i ∈ B, s i = z' i))).map f := by
      change (S.map f).filter _ = _
      rw [List.filter_map]
      congr 2
    rw [hFilter,List.map_map]
    simp only [Function.comp_def,B,card_map] at hh ⊢
    convert hh using 4
    funext s
    exact decide_eq_decide.mpr Iff.rfl

private def templateStates (K : ℚ) (hk : 1 ≤ K) (k : ℕ) :
    List ((labelGraph k).levelState (layers K)) :=
  (exists_three_wise_state_list (labelGraph k) K hk).choose

private lemma templateStates_length (K : ℚ) (hk : 1 ≤ K) (k : ℕ) :
    (templateStates K hk k).length = (nextPower (max k (2*layers K)))^3 := by
  simpa only [templateStates,labelGraph_k] using (exists_three_wise_state_list (labelGraph k) K hk).choose_spec.1

def stateTemplate (K : ℚ) (hk : 1 ≤ K) {k : ℕ} (i : Fin ((nextPower (max k (2*layers K)))^3))
    (rank : Fin k) : Fin (layers K) × Bool :=
  let e := (labelGraph k).componentRanks.trans (finCongr (labelGraph_k k))
  (templateStates K hk k).get (Fin.cast (templateStates_length K hk k).symm i) (e.symm rank)

/-- The precomputed assignments transfer through the canonical component numbering. -/
theorem admissible_small_states (G : Graph) (K : ℚ) (hk : 1 ≤ K) :
    let S := List.ofFn fun i => fun C => stateTemplate K hk i (G.componentRanks C)
    G.admissible (S.map fun s => (s,1/(S.length : ℝ))) := by
  classical
  let xs := templateStates K hk G.k
  let e := templateStateEquiv G
  let build (i : Fin ((nextPower (max G.k (2*layers K)))^3)) : G.levelState (layers K) :=
    fun C => stateTemplate K hk i (G.componentRanks C)
  let S := List.ofFn build
  let f (s : (labelGraph G.k).levelState (layers K)) : G.levelState (layers K) := s ∘ e
  have h : (labelGraph G.k).admissible (xs.map fun s => (s,1/(xs.length : ℝ))) :=
    (exists_three_wise_state_list (labelGraph G.k) K hk).choose_spec.2
  have hS : S = xs.map f := by
    apply List.ext_getElem
    · rw [List.length_map]
      exact (List.length_ofFn (f := build)).trans (templateStates_length K hk G.k).symm
    · intro i _ _
      rw [List.getElem_map]
      change (List.ofFn build)[i] = _
      rw [List.getElem_ofFn]
      rfl
  change G.admissible (S.map fun s => (s,1/(S.length : ℝ)))
  rw [hS]
  exact admissible_reindex _ _ e xs h

end BoundedWeights
