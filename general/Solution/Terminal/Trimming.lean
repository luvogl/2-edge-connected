module

public import Solution.Matching.MatchRoom
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Trim the terminal guide using the overload fractions of its incident blocks. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def terminalDegree (T : Terminal G) (x : Guide G) (v : Shore G) : ℚ :=
  G.matchMass x (G.cut T.labels v)

@[expose] def terminalOverload (T : Terminal G) (x : Guide G) (v : Shore G) : ℚ :=
  max 0 (G.terminalDegree T x v - T.demand v)

@[expose] def overloadFraction (T : Terminal G) (x : Guide G) (v : Shore G) : ℚ :=
  G.terminalOverload T x v / G.terminalDegree T x v

@[expose] def trimFraction (T : Terminal G) (x : Guide G) (e : E G) : ℚ :=
  ∑ v ∈ T.blocks with e ∈ G.cut T.labels v, G.overloadFraction T x v

@[expose] def trimmedTerminal (T : Terminal G) (x : Guide G) : Guide G :=
  fun e => if e ∈ T.labels then max 0 (x e - x e * G.trimFraction T x e) else 0

@[expose] def terminalLoss (T : Terminal G) (x : Guide G) (v : Shore G) : ℚ :=
  G.terminalDegree T x v - G.terminalDegree T (G.trimmedTerminal T x) v

theorem terminalDegree_nonneg (T : Terminal G) (x : Guide G) (hx : ∀ e, 0 ≤ x e) (v : Shore G) :
    0 ≤ G.terminalDegree T x v :=
  sum_nonneg (fun e _ => hx e)

theorem overloadFraction_bounds (T : Terminal G) (x : Guide G) (hx : ∀ e, 0 ≤ x e) (v : Shore G) :
    G.overloadFraction T x v ∈ Set.Icc (0:ℚ) 1 := by
  let d := G.terminalDegree T x v
  have hd := G.terminalDegree_nonneg T x hx v
  refine ⟨div_nonneg (le_max_left _ _) hd,?_⟩
  by_cases h0 : d = 0
  · simp [overloadFraction,show G.terminalDegree T x v = 0 from h0]
  · have hq : G.terminalOverload T x v ≤ d := max_le hd (sub_le_self _ (Nat.cast_nonneg _))
    exact div_le_one_of_le₀ hq hd

theorem terminal_degree_mul_overloadFraction (T : Terminal G) (x : Guide G) (v : Shore G) :
    G.terminalDegree T x v * G.overloadFraction T x v = G.terminalOverload T x v := by
  by_cases h0 : G.terminalDegree T x v = 0
  · simp [h0,terminalOverload]
  · unfold overloadFraction
    rw [mul_comm,div_mul_cancel₀ _ h0]

theorem trimmedTerminal_bounds (T : Terminal G) (x : Guide G) (hx : ∀ e, 0 ≤ x e) (e : E G) :
    0 ≤ G.trimmedTerminal T x e ∧ G.trimmedTerminal T x e ≤ x e := by
  have hf : 0 ≤ G.trimFraction T x e := sum_nonneg (fun v _ => (G.overloadFraction_bounds T x hx v).1)
  unfold trimmedTerminal
  split
  · exact ⟨le_max_left _ _,max_le (hx e) (sub_le_self _ (mul_nonneg (hx e) hf))⟩
  · exact ⟨le_rfl,hx e⟩

theorem trimmedTerminal_degree (T : Terminal G) (x : Guide G) (hx : ∀ e, 0 ≤ x e) {v : Shore G}
    (hv : v ∈ T.blocks) : G.terminalDegree T (G.trimmedTerminal T x) v ≤ T.demand v := by
  have hEdge (e : E G) (he : e ∈ G.cut T.labels v) :
      G.trimmedTerminal T x e ≤ x e * (1-G.overloadFraction T x v) := by
    have hc : G.overloadFraction T x v ≤ G.trimFraction T x e :=
      single_le_sum (fun u _ => (G.overloadFraction_bounds T x hx u).1) (mem_filter.mpr ⟨hv,he⟩)
    have hMember := (G.mem_cut_iff T.labels v e).mp he
    rw [trimmedTerminal,ite_eq_left hMember.1]
    apply max_le (mul_nonneg (hx e) (sub_nonneg.mpr (G.overloadFraction_bounds T x hx v).2))
    calc
      _ ≤ x e - x e * G.overloadFraction T x v := sub_le_sub_left (mul_le_mul_of_nonneg_left hc (hx e)) _
      _ = _ := by ring
  calc
    _ ≤ ∑ e ∈ G.cut T.labels v, x e * (1-G.overloadFraction T x v) := sum_le_sum hEdge
    _ = G.terminalDegree T x v - G.terminalOverload T x v := by
      rw [← sum_mul]
      change G.terminalDegree T x v * (1-G.overloadFraction T x v) = _
      rw [mul_sub,mul_one,G.terminal_degree_mul_overloadFraction]
    _ ≤ _ := by
      have h := le_max_right (0:ℚ) (G.terminalDegree T x v - T.demand v)
      change G.terminalDegree T x v - T.demand v ≤ G.terminalOverload T x v at h
      linarith

theorem trimmedTerminal_mass (T : Terminal G) (x : Guide G) (hx : ∀ e, 0 ≤ x e) :
    G.matchMass x T.labels - G.matchMass (G.trimmedTerminal T x) T.labels ≤ ∑ v ∈ T.blocks, G.terminalOverload T x v := by
  unfold matchMass
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ T.labels, x e * G.trimFraction T x e := sum_le_sum fun e he => by
      rw [trimmedTerminal,ite_eq_left he]
      linarith only [le_max_right (0:ℚ) (x e-x e*G.trimFraction T x e)]
    _ = ∑ v ∈ T.blocks, G.terminalOverload T x v := by
      simp only [trimFraction,sum_filter,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      calc
        _ = ∑ e ∈ T.labels with e ∈ G.cut T.labels v, x e * G.overloadFraction T x v := by
          rw [sum_filter]
          apply sum_congr rfl
          intro e _
          by_cases h : e ∈ G.cut T.labels v <;> simp [h]
        _ = G.terminalOverload T x v := by
          have he : T.labels.filter (fun e => e ∈ G.cut T.labels v) = G.cut T.labels v := by
            ext e
            exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(G.mem_cut_iff _ _ _).mp h |>.1,h⟩⟩
          rw [he,← sum_mul]
          exact G.terminal_degree_mul_overloadFraction T x v

theorem terminal_cut_count (T : Terminal G) (ht : G.terminalOK T) {e : E G} (he : e ∈ T.labels) :
    (T.blocks.filter fun v => e ∈ G.cut T.labels v).card = 2 := by
  obtain ⟨v,hv,w,hw,hvw,hvE,hwE⟩ := ht.2.2 e he
  have hd := ht.2.1 v hv w hw hvw
  have hL : (G.ends e).1 ∉ w := fun h => disjoint_left.mp hd hvE h
  have hR : (G.ends e).2 ∉ v := fun h => disjoint_left.mp hd h hwE
  have hEq : T.blocks.filter (fun s => e ∈ G.cut T.labels s) = {v,w} := by
    ext s
    simp only [mem_filter,mem_insert,mem_singleton,G.mem_cut_iff]
    constructor
    · rintro ⟨hs,_,hCut⟩
      by_contra! hne
      have hv' : (G.ends e).1 ∉ s := fun h => disjoint_left.mp (ht.2.1 s hs v hv hne.1) h hvE
      have hw' : (G.ends e).2 ∉ s := fun h => disjoint_left.mp (ht.2.1 s hs w hw hne.2) h hwE
      exact hCut (by simp [hv',hw'])
    · rintro (rfl | rfl)
      · exact ⟨hv,he,by simp [hvE,hR]⟩
      · exact ⟨hw,he,by simp [hL,hwE]⟩
  simp [hEq,hvw]

theorem terminalLoss_total (T : Terminal G) (x : Guide G) (ht : G.terminalOK T) :
    (∑ v ∈ T.blocks, G.terminalLoss T x v) = 2*(G.matchMass x T.labels - G.matchMass (G.trimmedTerminal T x) T.labels) := by
  let t (e : E G) := x e - G.trimmedTerminal T x e
  have hsum (v : Shore G) : G.terminalLoss T x v = ∑ e ∈ T.labels with e ∈ G.cut T.labels v, t e := by
    unfold terminalLoss terminalDegree matchMass
    rw [← sum_sub_distrib]
    congr 1
    ext e
    exact ⟨fun h => mem_filter.mpr ⟨(G.mem_cut_iff _ _ _).mp h |>.1,h⟩,fun h => (mem_filter.mp h).2⟩
  simp_rw [hsum,sum_filter]
  rw [sum_comm]
  unfold matchMass
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro e he
  rw [← sum_filter,sum_const,nsmul_eq_mul,G.terminal_cut_count T ht he]
  rfl

end WeightedECSS.Graph
