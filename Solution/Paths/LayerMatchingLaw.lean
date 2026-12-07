module

public import Solution.Paths.LayerMatchingMachine
import Solution.Graph.DegreeAccounting
import Solution.Paths.LayerStates
import Solution.Paths.MatchingLaw
import Solution.Paths.StateOutcomes
import Solution.Probability.FiniteMean

/-! Project the verified mixture to graph matchings and apply the path-count bound. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

private lemma Graph.mem_matchingArcSet (G : Graph) (y : Fin (G.m+G.m) → ℚ) (a : Arc G) :
    a ∈ G.matchingArcSet y ↔ 0 < y (G.bidirectedArc.symm a) := by
  simp only [Graph.matchingArcSet,positiveVectorMask,mem_image,mem_filter,mem_univ,true_and]
  refine ⟨?_,fun h => ⟨G.bidirectedArc.symm a,h,G.bidirectedArc.apply_symm_apply a⟩⟩
  rintro ⟨i,hi,rfl⟩
  simpa only [Equiv.symm_apply_apply] using hi

private lemma Graph.matchingArcSet_valid (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G)
    {y : Fin (G.m+G.m) → ℚ} (hy : G.layerMatching.scaledFeasible 1 y) (hBin : ∀ e, y e = 0 ∨ y e = 1)
    (hSupport : ∀ i, 0 < y i → 0 < G.y s (realPoint g) (G.bidirectedArc i)) :
    G.matching s (realPoint g) (G.matchingArcSet y) := by
  let T := positiveVectorMask y
  have hAtom : y = MatchingSystem.atom T := by
    funext i
    rcases hBin i with h | h
    · simp [MatchingSystem.atom,T,positiveVectorMask,h]
    · simp [MatchingSystem.atom,T,positiveVectorMask,h]
  have hBox := (G.layerMatching.scaledFeasible_iff 1 y).mp hy
  have hCard (tail : Bool) (v : Fin G.k) : (T.filter (fun j => G.layerMatching.side tail j = v)).card ≤ 1 := by
    have hf : matchingLoad (G.layerMatching.side tail) y v ≤ 1 := by
      cases tail
      · exact hBox.2.2.2 v
      · exact hBox.2.2.1 v
    rw [hAtom,MatchingSystem.load_atom] at hf
    norm_cast at hf
    convert hf using 2
    ext j
    simp only [mem_filter]
  have hIdx (tail : Bool) {a b : Arc G} (ha : a ∈ G.matchingArcSet y) (hb : b ∈ G.matchingArcSet y)
      (he : G.layerMatching.side tail (G.bidirectedArc.symm a) = G.layerMatching.side tail (G.bidirectedArc.symm b)) : a = b := by
    let r := G.layerMatching.side tail (G.bidirectedArc.symm b)
    have hA : G.bidirectedArc.symm a ∈ T.filter (fun j => G.layerMatching.side tail j = r) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(G.mem_matchingArcSet y a).mp ha⟩,he⟩
    have hB : G.bidirectedArc.symm b ∈ T.filter (fun j => G.layerMatching.side tail j = r) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(G.mem_matchingArcSet y b).mp hb⟩,rfl⟩
    exact G.bidirectedArc.symm.injective (card_le_one.mp (hCard tail r) _ hA _ hB)
  refine ⟨fun a ha => ?_,fun a ha b hb hn => ⟨?_,?_⟩⟩
  · simpa only [Equiv.apply_symm_apply] using hSupport (G.bidirectedArc.symm a) ((G.mem_matchingArcSet y a).mp ha)
  · intro he
    apply hn (hIdx true ha hb ?_)
    simpa only [MatchingSystem.side,ite_true,Graph.layerMatching,Equiv.apply_symm_apply] using congrArg G.componentRanks he
  · intro he
    apply hn (hIdx false ha hb ?_)
    simpa only [MatchingSystem.side,Bool.false_eq_true,ite_false,Graph.layerMatching,Equiv.apply_symm_apply] using congrArg G.componentRanks he

private lemma cast_weighted_sum {α : Type} (xs : List α) (w : α → ℚ) :
    (((xs.map w).sum : ℚ) : ℝ) = (xs.map (fun a => (w a : ℝ))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

lemma Graph.layeredOutcomeList_spec (G : Graph) (K : ℚ) (g : Guide G) (hx : G.pathContext K (realPoint g))
    (s : G.levelState (layers K)) (xs : List (MatchingPeelItem (G.m+G.m)))
    (hm : MatchingLaw G.layerMatching xs 1 (G.layerCappedVector s g)) :
    let L := G.layeredOutcomeList xs
    distribution L ∧
      (∀ o ∈ L, G.matching s (realPoint g) o.1.1 ∧ G.trimmed o.1.1 o.1.2 ∧
        G.pathOutcome (G.free ∪ o.1.2)) ∧
      mean L (fun o => G.price o.2) ≤ ∑ a : Arc G, G.c a.1 * G.y s (realPoint g) a ∧
      mean L (fun o => (G.components (G.free ∪ o.2)).card) ≤ G.k + G.k/(layers K:ℝ) -
        (∑ a : Arc G, G.y s (realPoint g) a) + G.overload s (realPoint g) := by
  let rawLaw : Mix (Arcs G) := xs.map fun z => (G.matchingArcSet z.1,z.2)
  let wrap (M : Arcs G) : Outcome G := (M,G.trimMatching M)
  let L := G.layeredOutcomeList xs
  have hCap := capped_layer_weights_spec G K g hx s
  have hT (z : MatchingPeelItem (G.m+G.m)) (hz : z ∈ xs) :
      G.matching s (realPoint g) (G.matchingArcSet z.1) := by
    apply G.matchingArcSet_valid s g (hm.1 z hz).2.2 (hm.1 z hz).2.1
    intro i hi
    have hb (a : MatchingPeelItem (G.m+G.m)) (ha : a ∈ xs) : 0 ≤ a.2*a.1 i :=
      mul_nonneg (hm.1 a ha).1.le (G.layerMatching.scaledFeasible_box (hm.1 a ha).2.2 i).1
    have hn (q : ℚ) (hq : q ∈ xs.map (fun a => a.2*a.1 i)) : 0 ≤ q := by
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hq
      exact he ▸ hb a ha
    have hTerm : z.2*z.1 i ≤ (xs.map fun a => a.2*a.1 i).sum :=
      List.single_le_sum hn _ (List.mem_map_of_mem hz)
    rw [hm.2.2 i] at hTerm
    have hPos : 0 < G.layerCappedVector s g i := (mul_pos (hm.1 z hz).1 hi).trans_le hTerm
    exact (show (0:ℝ) < cappedGuide G g s (G.bidirectedArc i) by exact_mod_cast hPos).trans_le (hCap.1 (G.bidirectedArc i)).2
  have hD : distribution rawLaw := by
    refine ⟨fun a ha => ?_,?_⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      exact (hm.1 z hz).1.le
    · simpa only [rawLaw,List.map_map,Function.comp_def] using hm.2.1
  have hMean (a : Arc G) : mean rawLaw (fun M => if a ∈ M then 1 else 0) = cappedGuide G g s a := by
    let i := G.bidirectedArc.symm a
    have hEq (z : MatchingPeelItem (G.m+G.m)) (hz : z ∈ xs) :
        (if a ∈ G.matchingArcSet z.1 then (1:ℝ) else 0) = z.1 i := by
      have hMem := G.mem_matchingArcSet z.1 a
      change a ∈ G.matchingArcSet z.1 ↔ 0 < z.1 i at hMem
      rcases (hm.1 z hz).2.1 i with h | h
      · have ha : a ∉ G.matchingArcSet z.1 := fun hh => (lt_irrefl 0) (h ▸ hMem.mp hh)
        simp only [ite_eq_right ha,h,Rat.cast_zero]
      · have ha : a ∈ G.matchingArcSet z.1 := hMem.mpr (h.symm ▸ zero_lt_one)
        simp only [ite_eq_left ha,h,Rat.cast_one]
    have hc := congrArg (fun q : ℚ => (q : ℝ)) (hm.2.2 i)
    rw [cast_weighted_sum] at hc
    simp only [Rat.cast_mul,Graph.layerCappedVector,Function.comp_def,i,Equiv.apply_symm_apply] at hc
    simp only [mean,rawLaw,List.map_map,Function.comp_def]
    rw [← hc]
    congr 1
    exact List.map_congr_left (fun z hz => congrArg ((z.2:ℝ)*·) (hEq z hz))
  have hTrim (z : MatchingPeelItem (G.m+G.m)) (hz : z ∈ xs) :=
    G.trimMatching_spec (layers_at_least_three hx.1.1) hx.2.1 (hT z hz)
  have hMeanL (f : Outcome G → ℝ) : mean L f = mean rawLaw (fun M => f (wrap M)) := by
    simp only [L,Graph.layeredOutcomeList,rawLaw,mean,List.map_map,Function.comp_def,wrap]
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact (hm.1 z hz).1.le
  · simpa only [Graph.layeredOutcomeList,List.map_map,Function.comp_def] using hm.2.1
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact ⟨hT z hz,(hTrim z hz).1,(hTrim z hz).2.1⟩
  · rw [hMeanL]
    calc
      _ ≤ mean rawLaw (fun M => ∑ a ∈ M, (G.c a.1:ℝ)) := mean_mono rawLaw hD.1 (fun a ha => by
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
        exact (trimmed_price_and_components G (hT z hz) hx.2.1 (hTrim z hz).1 (hTrim z hz).2.2).1)
      _ = ∑ a : Arc G, (G.c a.1 : ℝ) * cappedGuide G g s a := mean_matching_weight G hMean _
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hCap.1 a).2 (by exact_mod_cast G.nonneg a.1)
  · rw [hMeanL]
    have hSize : mean rawLaw (fun M => (M.card : ℝ)) = ∑ a : Arc G, (cappedGuide G g s a:ℝ) := by
      simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul] using mean_matching_weight G hMean (fun _ => (1:ℝ))
    have hPoint : mean rawLaw (fun M => ((G.components (G.free ∪ (wrap M).2)).card : ℝ)) ≤
        mean rawLaw (fun M => G.k+G.k/(layers K:ℝ)-(M.card:ℝ)) := mean_mono rawLaw hD.1 (fun a ha => by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      exact (trimmed_price_and_components G (hT z hz) hx.2.1 (hTrim z hz).1 (hTrim z hz).2.2).2)
    rw [mean_sub,mean_const rawLaw hD,hSize] at hPoint
    exact hPoint.trans (by linarith only [hCap.2.2.2])

end BoundedWeights
