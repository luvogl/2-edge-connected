module

public import Solution.Optimization.BidirectedEncoding
import Solution.Flow.CutAugmentation
import Solution.Flow.EnteringArcs
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms

/-! Project the selected directed capacities back to the original edge labels. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def projectPurchaseMask : Machine :=
  (Machine.takeCountedPrefix.pairOutput Machine.dropCountedPrefix).compose (Machine.zipMasks (· || ·))

private lemma runs_projectPurchaseMask {m : ℕ} (A B : Finset (Fin m)) :
    projectPurchaseMask.runs (frameWord (List.replicate m true) (setWord A ++ setWord B)) (setWord (A ∪ B)) := by
  have h₁ := Machine.runs_takeCountedPrefix (setWord A) (setWord B)
  have h₂ := Machine.runs_dropCountedPrefix (setWord A) (setWord B)
  have he : (setWord A).length = m := by simp [setWord]
  rw [he] at h₁ h₂
  have hz := Machine.runs_zipMasks (· || ·) (setWord A) (setWord B) (by simp [setWord])
  rw [zipMasks_setWord (· || ·) A B (A ∪ B) (by simp [Bool.decide_or])] at hz
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ h₁ h₂) hz

noncomputable def Machine.cutPurchase : Machine :=
  let count := Machine.keepFrameContext.compose Machine.edgeCount
  let directed := Machine.encodeBidirectedPurchase.compose Machine.minimumRootedPurchase
  (count.pairOutput directed).compose projectPurchaseMask

/-- Find a supported integral purchase, charging only the specified labels. -/
theorem Machine.runs_cutPurchase (G : Graph) (hn : 0 < G.n) (paid : Edges G) (q : Guide G)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hcut : ∀ S, G.proper S → 2 ≤ ∑ e ∈ G.cut univ S, (q e : ℝ)) :
    ∃ H : Edges G, Machine.cutPurchase.runs
      (frameWord (graphWord G) (frameWord (setWord (univ.filter fun e => 0 < q e)) (setWord paid))) (setWord H) ∧
      G.feasible H ∧ (∀ e ∈ H, 0 < q e) ∧
      let c : Point G := fun e => if e ∈ paid then G.c e else 0
      (∑ e ∈ H, c e) ≤ 2 * ∑ e, c e * q e := by
  let allowed : Edges G := univ.filter fun e => 0 < q e
  let r : V G := ⟨0,hn⟩
  let N := G.bidirectedPurchase r allowed paid
  let c (e : E G) : ℚ := if e ∈ paid then G.c e else 0
  let Q (a : Fin N.m) := q (G.bidirectedArc a).1
  have hc (e : E G) : 0 ≤ c e := by
    unfold c
    split <;> first | exact G.nonneg e | exact le_rfl
  have hcutEq (z : Arc G → ℚ) (S : Shore G) :
      directedCutValue N.tail N.head (z ∘ G.bidirectedArc) S =
        directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) z S := by
    unfold directedCutValue
    exact Fintype.sum_equiv G.bidirectedArc _ _ (fun _ => rfl)
  have hQ : N.feasible Q := by
    constructor
    · intro a
      refine ⟨(hq _).1,?_⟩
      change q (G.bidirectedArc a).1 ≤ if decide ((G.bidirectedArc a).1 ∈ allowed) then 1 else 0
      by_cases ha : 0 < q (G.bidirectedArc a).1
      · simpa only [allowed,mem_filter,mem_univ,true_and,ha,decide_true,ite_true] using (hq (G.bidirectedArc a).1).2
      · simpa only [allowed,mem_filter,mem_univ,true_and,ha,decide_false,Bool.false_eq_true,ite_false] using (le_of_not_gt ha)
    · intro S hS hr
      have h := hcut S ⟨hS,fun e => hr (e.symm ▸ mem_univ r)⟩
      calc
        (2:ℚ) ≤ ∑ e ∈ G.cut univ S, q e := by exact_mod_cast h
        _ = directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) (fun a => q a.1) S :=
          (directedCutValue_of_edge_caps G q S).symm
        _ = directedCutValue N.tail N.head Q S := (hcutEq (fun a => q a.1) S).symm
  obtain ⟨p,hp,hp01,hmin,hMachine⟩ := Machine.runs_minimumRootedPurchase N ⟨Q,hQ⟩
  let z (a : Arc G) : ℚ := p (G.bidirectedArc.symm a)
  let y : Arc G → ℝ := fun a => z a
  let H := directedPurchaseProjection G y
  have hy (a : Arc G) : y a = 0 ∨ y a = 1 := by
    change (z a : ℝ) = 0 ∨ (z a : ℝ) = 1
    exact_mod_cast hp01 (G.bidirectedArc.symm a)
  have hs (a : Arc G) (ha : (q a.1 : ℝ) = 0) : y a = 0 := by
    have ha' : q a.1 = 0 := by exact_mod_cast ha
    have he := (hp.1 (G.bidirectedArc.symm a))
    have hz : z a = 0 := le_antisymm (by
      simpa [N,Graph.bidirectedPurchase,allowed,ha',z] using he.2) he.1
    change (z a : ℝ) = 0
    exact_mod_cast hz
  have hcuts (S : Shore G) (hS : S.Nonempty) (hr : r ∉ S) :
      (2:ℝ) ≤ directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) y S := by
    have hfun : p = z ∘ G.bidirectedArc := by
      funext i
      exact congrArg p (G.bidirectedArc.symm_apply_apply i).symm
    have he' : (2:ℚ) ≤ directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) z S := by
      calc
        (2:ℚ) ≤ directedCutValue N.tail N.head p S := hp.2 S hS hr
        _ = directedCutValue N.tail N.head (z ∘ G.bidirectedArc) S := congrArg (fun f => directedCutValue N.tail N.head f S) hfun
        _ = _ := hcutEq z S
    have hCast (a : Arc G) : ((if (G.arcEnds a).1 ∉ S ∧ (G.arcEnds a).2 ∈ S then z a else 0 : ℚ) : ℝ) =
        if (G.arcEnds a).1 ∉ S ∧ (G.arcEnds a).2 ∈ S then y a else 0 := by split <;> simp_all [y]
    simpa only [directedCutValue,Rat.cast_sum,Rat.cast_ofNat,hCast] using (Rat.cast_le (K := ℝ)).mpr he'
  have hcc (e : E G) : (0:ℝ) ≤ c e := by exact_mod_cast hc e
  have hcost : (∑ a : Arc G, (c a.1 : ℝ) * y a) ≤ ∑ a : Arc G, (c a.1 : ℝ) * (q a.1 : ℝ) := by
    have h₁ : (∑ a, N.price a * p a) = ∑ a : Arc G, c a.1 * z a :=
      Fintype.sum_equiv G.bidirectedArc _ _ (fun a => by
        have he : z (G.bidirectedArc a) = p a := congrArg p (G.bidirectedArc.symm_apply_apply a)
        rw [he]
        rfl)
    have h₂ : (∑ a, N.price a * Q a) = ∑ a : Arc G, c a.1 * q a.1 :=
      Fintype.sum_equiv G.bidirectedArc _ _ (fun _ => rfl)
    have h := hmin Q hQ
    rw [h₁,h₂] at h
    simpa only [y,Rat.cast_sum,Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr h
  obtain ⟨hFeas,hSup,hCost⟩ := supported_cut_projection G r (realPoint q) (fun e => c e) hcc y hy hs
    (fun e => by simpa only [realPoint,Rat.cast_nonneg] using (hq e).1) hcuts hcost
  let A : Edges G := univ.filter fun e => 0 < z (e,false)
  let B : Edges G := univ.filter fun e => 0 < z (e,true)
  have hAB : A ∪ B = H := by
    ext e
    have h1 (a : Arc G) : 0 < z a ↔ y a = 1 := by
      have hx : 0 < z a ↔ (0:ℝ) < y a := by simp only [y,Rat.cast_pos]
      rcases hy a with he | he <;> simp [hx,he]
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and,h1,H,directedPurchaseProjection,mem_image]
    constructor
    · rintro (h | h)
      · exact ⟨(e,false),h,rfl⟩
      · exact ⟨(e,true),h,rfl⟩
    · rintro ⟨⟨e',b⟩,h,rfl⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
  have hList : (List.ofFn fun a : Fin N.m => decide (0 < p a)) = setWord A ++ setWord B := by
    change (List.ofFn fun a : Fin (G.m+G.m) => decide (0 < p a)) = _
    have hfun : (fun a : Fin (G.m+G.m) => decide (0 < p a)) =
        (fun b : Arc G => decide (0 < z b)) ∘ G.bidirectedArc := by
      funext a
      exact congrArg (fun x : ℚ => decide (0 < x)) (congrArg p (G.bidirectedArc.symm_apply_apply a).symm)
    rw [hfun,G.ofFn_bidirectedArc]
    simp [A,B,setWord]
  rw [hList] at hMachine
  let input := frameWord (graphWord G) (frameWord (setWord allowed) (setWord paid))
  have hM : Machine.edgeCount.runs (graphWord G) (List.replicate G.m true) := by
    simpa only [List.append_nil] using Machine.runs_edgeCount G []
  have hCount := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (graphWord G) (frameWord (setWord allowed) (setWord paid))) hM
  have hD := Machine.runs_compose _ _ _ _ _ (Machine.runs_encodeBidirectedPurchase G hn allowed paid) hMachine
  have hOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hCount hD) (runs_projectPurchaseMask A B)
  rw [hAB] at hOut
  have hCast (e : E G) : (c e : ℝ) = if e ∈ paid then (G.c e : ℝ) else 0 := by by_cases h : e ∈ paid <;> simp [c,h]
  exact ⟨H,hOut,hFeas,fun e he => by simpa only [realPoint,Rat.cast_pos] using hSup e he,
    by simpa only [hCast,realPoint] using hCost⟩

end BoundedWeights
