module

public import Model
public import Solution.Paths.LoadBanks
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Paths.TerminalLinks

/-! The conditional mean loads are charged to the terminal excess. -/

@[expose] public section
noncomputable section
open Finset hiding expect
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

variable (G : Graph)

private def vertexArcs (v : V G) (d : Bool) : Arcs G := by
  classical
  exact univ.filter fun a => a.1 ∈ G.terminalLinks ∧ nearEndpoint G d a = v

private lemma mem_vertexArcs {v : V G} {d : Bool} {a : Arc G} :
    a ∈ vertexArcs G v d ↔ a.1 ∈ G.terminalLinks ∧ nearEndpoint G d a = v := by
  classical
  simp [vertexArcs]

private lemma image_vertexArcs (v : V G) (d : Bool) :
    (vertexArcs G v d).image Prod.fst = G.cut G.terminalLinks {v} := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨f,b⟩,hf,rfl⟩ := mem_image.mp he
    obtain ⟨hlink,hnear⟩ := (mem_vertexArcs G).mp hf
    have hd := arc_component_distinct G d (f,b) hlink
    have hfar : remoteEndpoint G d (f,b) ≠ v := by
      intro heq
      rw [hnear, heq] at hd
      exact hd rfl
    apply (mem_cut_iff G _ _ _).mpr
    refine ⟨hlink,?_⟩
    cases d <;> cases b <;> simp [nearEndpoint, remoteEndpoint, arcEnds] at hnear hfar
    · simp [hnear,hfar]
    · simp [hnear,hfar]
    · simp [hnear,hfar]
    · simp [hnear,hfar]
  · intro he
    obtain ⟨hlink,hcross⟩ := (mem_cut_iff G _ _ _).mp he
    simp only [mem_singleton] at hcross
    by_cases h₁ : (G.ends e).1 = v
    · have h : nearEndpoint G d (e,!d) = v := by cases d <;> simpa [nearEndpoint, arcEnds] using h₁
      exact mem_image.mpr ⟨(e,!d),(mem_vertexArcs G).mpr ⟨hlink,h⟩,rfl⟩
    · have h₂ : (G.ends e).2 = v := by
        by_contra hn
        exact hcross (iff_of_false h₁ hn)
      have h : nearEndpoint G d (e,d) = v := by cases d <;> simpa [nearEndpoint, arcEnds] using h₂
      exact mem_image.mpr ⟨(e,d),(mem_vertexArcs G).mpr ⟨hlink,h⟩,rfl⟩

private lemma vertexArcs_inj (v : V G) (d : Bool) :
    (↑(vertexArcs G v d) : Set (Arc G)).InjOn Prod.fst := by
  rintro ⟨e,b⟩ he ⟨f,c⟩ hf heq
  change e = f at heq
  subst f
  obtain ⟨hlink,hnear⟩ := (mem_vertexArcs G).mp he
  obtain ⟨_,hother⟩ := (mem_vertexArcs G).mp hf
  have hdiff := arc_component_distinct G d (e,b) hlink
  rw [hnear] at hdiff
  cases d <;> cases b <;> cases c
  all_goals first | rfl | (exfalso; exact hdiff (congrArg G.comp (by simpa [remoteEndpoint, nearEndpoint, arcEnds] using hother.symm)))

private lemma sum_componentArcs_by_vertex {M : Type} [AddCommMonoid M] (i : FreeComponent G) (d : Bool)
    (f : V G → E G → M) :
    (∑ a ∈ componentArcs G i d, f (nearEndpoint G d a) a.1) =
      ∑ v ∈ G.terminals i.val, ∑ e ∈ G.cut G.terminalLinks {v}, f v e := by
  classical
  have hmap (a : Arc G) (ha : a ∈ componentArcs G i d) : nearEndpoint G d a ∈ G.terminals i.val := by
    obtain ⟨ht,hi⟩ := (mem_componentArcs G).mp ha
    obtain ⟨_,h₁,h₂⟩ := (terminalLinks_spec G).mp ht
    refine (terminals_spec G).mpr ⟨(vertex_mem_freeComponent G _ _).mpr hi,?_⟩
    obtain ⟨e,b⟩ := a
    cases d <;> cases b <;> simp [nearEndpoint, arcEnds] at *
    · exact h₂
    · exact h₁
    · exact h₁
    · exact h₂
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro v hv
  have hi := (vertex_mem_freeComponent G v i).mp ((terminals_spec G).mp hv).1
  have hset : (componentArcs G i d).filter (fun a => nearEndpoint G d a = v) = vertexArcs G v d := by
    ext a
    simp only [mem_filter, mem_componentArcs, mem_vertexArcs]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩
  have hsum : (∑ a ∈ vertexArcs G v d, f (nearEndpoint G d a) a.1) =
      ∑ a ∈ vertexArcs G v d, f v a.1 := by
    apply sum_congr rfl
    intro a ha
    rw [((mem_vertexArcs G).mp ha).2]
  rw [hset, hsum, ← image_vertexArcs G v d, sum_image (vertexArcs_inj G v d)]

/-- The mean before averaging over the local component's orientation. -/
def componentLoadMean (x : Point G) (i : FreeComponent G) (d b : Bool) : ℝ :=
  ∑ a ∈ componentArcs G i d, x a.1 * portValue G (nearEndpoint G d a) d b

lemma load_eq_componentArcs {l : ℕ} (s : G.levelState l) (x : Point G) (i : FreeComponent G) (d : Bool) :
    G.load s x i.val d = ∑ a ∈ componentArcs G i d, G.y s x a := by
  classical
  unfold load componentArcs
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  change (if nearEndpoint G d a ∈ i.val then G.y s x a else 0) = _
  simp only [vertex_mem_freeComponent]
  by_cases h : a.1 ∈ G.terminalLinks
  · simp [h]
  · have hz : G.y s x a = 0 := by simp [y,h]
    simp [h,hz]

private lemma componentLoadMean_bound (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (i : FreeComponent G) (d b : Bool) :
    max 0 (componentLoadMean G x i d b - 1) ≤ ∑ v ∈ G.terminals i.val,
      portValue G v d b * ((∑ e ∈ G.cut G.links {v}, x e) - G.demand v) := by
  have hsum : componentLoadMean G x i d b =
      ∑ v ∈ G.terminals i.val, portValue G v d b * ∑ e ∈ G.cut G.terminalLinks {v}, x e := by
    unfold componentLoadMean
    rw [sum_componentArcs_by_vertex G i d (fun v e => x e * portValue G v d b)]
    apply sum_congr rfl
    intro v _
    rw [mul_sum]
    exact sum_congr rfl fun e _ => mul_comm _ _
  have hport := portValue_demand G i hx.2.1 hx.1.2.2.1.2.1 d b
  have hexcess := (path_excess G K x hx).2
  apply max_le
  · exact sum_nonneg fun v _ => mul_nonneg (portValue_nonneg_le_one G v d b).1 (hexcess v)
  · rw [hsum, ← hport, ← sum_sub_distrib]
    apply sum_le_sum
    intro v _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (portValue_nonneg_le_one G v d b).1
    apply sub_le_sub_right
    exact sum_le_sum_of_subset_of_nonneg (cut_mono G ((terminalLinks_subset G).trans (lo_subset_links G)) {v})
      (fun e he _ => (cut_box G hx.1.2.2.2.2 ((mem_cut_iff G _ _ _).mp he).1).1)

/-- The excess bound holds for every realization of the orientation bits. -/
theorem sum_loadMean_excess (K : ℚ) (x : Point G) (hx : G.pathContext K x) (o : FreeComponent G → Bool) :
    (∑ i : FreeComponent G, ∑ d : Bool, max 0 (componentLoadMean G x i d (o i) - 1)) ≤ 2*G.slack x := by
  classical
  let excess (v : V G) := (∑ e ∈ G.cut G.links {v}, x e) - G.demand v
  have hi (i : FreeComponent G) : (∑ d : Bool, max 0 (componentLoadMean G x i d (o i) - 1)) ≤
      ∑ v ∈ G.terminals i.val, excess v := by
    rw [Fintype.sum_bool]
    have ht := componentLoadMean_bound G K x hx i true (o i)
    have hf := componentLoadMean_bound G K x hx i false (o i)
    refine (add_le_add ht hf).trans_eq ?_
    change (∑ v ∈ G.terminals i.val, portValue G v true (o i) * excess v) +
      (∑ v ∈ G.terminals i.val, portValue G v false (o i) * excess v) = _
    rw [← sum_add_distrib]
    simp only [← add_mul, portValue_sum_directions, one_mul]
  let all := (univ : Shore G).filter G.terminal
  have hset (i : FreeComponent G) : G.terminals i.val = all.filter (fun v => G.comp v = i) := by
    ext v
    simp only [terminals_spec, all, mem_filter, mem_univ, true_and, vertex_mem_freeComponent, and_comm]
  calc
    _ ≤ ∑ i : FreeComponent G, ∑ v ∈ G.terminals i.val, excess v := sum_le_sum fun i _ => hi i
    _ = ∑ v ∈ all, excess v := by simp only [hset]; exact sum_fiberwise _ G.comp excess
    _ ≤ ∑ v : V G, excess v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => (path_excess G K x hx).2 v)
    _ = _ := (path_excess G K x hx).1

lemma sum_componentArcs {M : Type} [AddCommMonoid M] (d : Bool) (f : Arc G → M) :
    (∑ i : FreeComponent G, ∑ a ∈ componentArcs G i d, f a) =
      ∑ a ∈ G.terminalLinks ×ˢ (univ : Finset Bool), f a := by
  classical
  let E := G.terminalLinks ×ˢ (univ : Finset Bool)
  have hset (i : FreeComponent G) : componentArcs G i d = E.filter (fun a => G.comp (nearEndpoint G d a) = i) := by
    ext a
    simp [E, mem_componentArcs]
  simp only [hset]
  exact sum_fiberwise _ (fun a => G.comp (nearEndpoint G d a)) f

end BoundedWeights
