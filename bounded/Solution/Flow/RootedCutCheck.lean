module

public import Solution.Flow.CutValueEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.FiniteLookup
import Solution.Machines.IndexedChoice
import Solution.Machines.IndexedQueries
import Solution.Machines.RationalComparison
import Solution.Machines.WordTransforms

/-! Check a common lower bound on all nonempty cuts away from a root. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Flow

@[expose] def Network.minShore (N : Network) (s t : Vertex N) : Finset (Vertex N) :=
  leastResidualShore N.tail N.head N.capacity
    (shortestAugmentingFlow N.tail N.head N.capacity N.arcLabels s t) t

lemma Network.minShore_spec (N : Network) (s t : Vertex N) (hne : s ≠ t) :
    t ∈ N.minShore s t ∧ s ∉ N.minShore s t ∧
      ∀ U : Finset (Vertex N), t ∈ U → s ∉ U →
        Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) ≤ Flow.directedCutValue N.tail N.head N.capacity U := by
  let f := shortestAugmentingFlow N.tail N.head N.capacity N.arcLabels s t
  obtain ⟨hf,hs⟩ := shortest_augmenting_flow_saturated N.tail N.head N.capacity N.nonneg N.arcLabels N.mem_arcLabels s t hne
  obtain ⟨ht,hs',_,hMin⟩ := least_residual_shore_cut_certificate N.tail N.head N.capacity f s t hf hs
  exact ⟨ht,hs',fun U ht hs => (hMin U ht hs).1⟩

lemma Network.rootedCutLower_iff (N : Network) (s : Vertex N) (d : ℚ) :
    (∀ U : Finset (Vertex N), U.Nonempty → s ∉ U → d ≤ Flow.directedCutValue N.tail N.head N.capacity U) ↔
      ∀ t, s ≠ t → d ≤ Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) := by
  constructor
  · intro h t hst
    obtain ⟨ht,hs,_⟩ := N.minShore_spec s t hst
    exact h _ ⟨t,ht⟩ hs
  · rintro h U ⟨t,ht⟩ hs
    have hst : s ≠ t := fun he => hs (he.symm ▸ ht)
    exact (h t hst).trans ((N.minShore_spec s t hst).2.2 U ht hs)

@[expose] def Network.rootedCutInput (N : Network) (s : Vertex N) (d : ℚ) : Word :=
  frameWord (List.replicate N.n true) (frameWord (List.replicate N.m true)
    (frameWord (List.replicate s.val true) (frameWord (ratWord d) N.table)))

private noncomputable def cutBelowAt : Machine :=
  let t := Machine.keepFrameContext
  let net := Machine.takeFramePayload
  let n := net.compose Machine.keepFrameContext
  let args := net.compose Machine.takeFramePayload
  let m := args.compose Machine.keepFrameContext
  let more := args.compose Machine.takeFramePayload
  let s := more.compose Machine.keepFrameContext
  let bounds := more.compose Machine.takeFramePayload
  let lower := bounds.compose Machine.keepFrameContext
  let table := bounds.compose Machine.takeFramePayload
  let same := (more.compose Machine.contextUnaryField).equalUnaryQuery Machine.contextUnaryField
  let shore := (n.pairOutput (m.pairOutput (s.pairOutput (t.pairOutput table)))).compose Machine.minimumSinkShore
  let value := (m.pairOutput (shore.pairOutput table)).compose Machine.directedCutValue
  let fail := (value.concatOutput lower).compose Machine.lessRat
  same.chooseQuery (Machine.mapWord (fun _ => []) [false]) fail

private lemma runs_cutBelowAt (N : Network) (s t : Vertex N) (d : ℚ) :
    cutBelowAt.runs (frameWord (List.replicate t.val true) (N.rootedCutInput s d))
      [decide (s ≠ t ∧ Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) < d)] := by
  let tWord := List.replicate t.val true
  let sWord := List.replicate s.val true
  let nWord := List.replicate N.n true
  let mWord := List.replicate N.m true
  let bounds := frameWord (ratWord d) N.table
  let more := frameWord sWord bounds
  let args := frameWord mWord more
  let net := N.rootedCutInput s d
  let w := frameWord tWord net
  have ht := Machine.runs_keepFrameContext tWord net
  have hNet := Machine.runs_takeFramePayload tWord net
  have hn := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_keepFrameContext nWord args)
  have ha := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_takeFramePayload nWord args)
  have hm := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext mWord more)
  have hMore := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload mWord more)
  have hs := Machine.runs_compose _ _ _ _ _ hMore (Machine.runs_keepFrameContext sWord bounds)
  have hb := Machine.runs_compose _ _ _ _ _ hMore (Machine.runs_takeFramePayload sWord bounds)
  have hd := Machine.runs_compose _ _ _ _ _ hb (Machine.runs_keepFrameContext (ratWord d) N.table)
  have hTbl := Machine.runs_compose _ _ _ _ _ hb (Machine.runs_takeFramePayload (ratWord d) N.table)
  have hS := Machine.runs_compose _ _ _ _ _ hMore (Machine.runs_contextUnaryField s.val bounds)
  have hT := Machine.runs_contextUnaryField t.val net
  have hSame := Machine.runs_equalUnaryQuery _ _ hS hT
  simp only [Fin.val_inj] at hSame
  have hFalse := Machine.runs_mapWord (fun _ => []) [false] w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hFalse
  refine Machine.runs_chooseQuery _ _ _ hSame ?_ ?_
  · intro h
    have he : s = t := of_decide_eq_true h
    have hf : decide (s ≠ t ∧ Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) < d) = false :=
      decide_eq_false (fun h => h.1 he)
    rw [hf]
    exact hFalse
  · intro h
    have he : s ≠ t := of_decide_eq_false h
    have hIn := Machine.runs_pairOutput _ _ w _ _ hn (Machine.runs_pairOutput _ _ w _ _ hm
      (Machine.runs_pairOutput _ _ w _ _ hs (Machine.runs_pairOutput _ _ w _ _ ht hTbl)))
    have hShore := Machine.runs_compose _ _ _ _ _ hIn (Machine.runs_minimumSinkShore N s t he)
    have hCut := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm
      (Machine.runs_pairOutput _ _ w _ _ hShore hTbl)) (Machine.runs_directedCutValue N (N.minShore s t))
    have hFail := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hCut hd)
      (Machine.runs_lessRat (Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t)) d)
    have hf : decide (s ≠ t ∧ Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) < d) =
        decide (Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) < d) :=
      decide_eq_decide.mpr ⟨And.right,fun hd => ⟨he,hd⟩⟩
    rw [hf]
    exact hFail

noncomputable def _root_.BoundedWeights.Machine.rootedCutCheck : Machine :=
  ((Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedExists cutBelowAt)).negateBit

theorem _root_.BoundedWeights.Machine.runs_rootedCutCheck (N : Network) (s : Vertex N) (d : ℚ) :
    Machine.rootedCutCheck.runs (N.rootedCutInput s d)
      [decide (∀ U : Finset (Vertex N), U.Nonempty → s ∉ U → d ≤ Flow.directedCutValue N.tail N.head N.capacity U)] := by
  let w := N.rootedCutInput s d
  have hN := Machine.runs_keepFrameContext (List.replicate N.n true)
    (frameWord (List.replicate N.m true) (frameWord (List.replicate s.val true) (frameWord (ratWord d) N.table)))
  have h := Machine.runs_indexedExists cutBelowAt N.n w _ (fun t => runs_cutBelowAt N s t d)
  have hcheck := Machine.runs_negateBit _ (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ hN (Machine.runs_identityWord w)) h)
  have hProp : (¬∃ t, s ≠ t ∧ Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) < d) ↔
      ∀ U : Finset (Vertex N), U.Nonempty → s ∉ U → d ≤ Flow.directedCutValue N.tail N.head N.capacity U := by
    rw [N.rootedCutLower_iff s d]
    simp only [not_exists,not_and,not_lt]
  simpa only [Machine.rootedCutCheck,← decide_not,hProp] using hcheck

/-- Check cuts containing at least one of the vertices in the given prefix. -/
noncomputable def _root_.BoundedWeights.Machine.rootedCutPrefixCheck : Machine :=
  (Machine.indexedExists cutBelowAt).negateBit

theorem _root_.BoundedWeights.Machine.runs_rootedCutPrefixCheck (N : Network) (s : Vertex N) (d : ℚ)
    (k : ℕ) (hk : k ≤ N.n) :
    Machine.rootedCutPrefixCheck.runs (frameWord (List.replicate k true) (N.rootedCutInput s d))
      [decide (∀ U : Finset (Vertex N), (∃ t ∈ U, t.val < k) → s ∉ U →
        d ≤ Flow.directedCutValue N.tail N.head N.capacity U)] := by
  let p (i : Fin k) := s ≠ i.castLE hk ∧ Flow.directedCutValue N.tail N.head N.capacity (N.minShore s (i.castLE hk)) < d
  have h := Machine.runs_indexedExists cutBelowAt k (N.rootedCutInput s d) p
    (fun i => runs_cutBelowAt N s (i.castLE hk) d)
  have hcheck := Machine.runs_negateBit _ h
  have hProp : (¬∃ i, p i) ↔ ∀ U : Finset (Vertex N), (∃ t ∈ U, t.val < k) → s ∉ U →
      d ≤ Flow.directedCutValue N.tail N.head N.capacity U := by
    constructor
    · rintro hn U ⟨t,ht,hk'⟩ hs
      let i : Fin k := ⟨t.val,hk'⟩
      have hst : s ≠ t := fun he => hs (he.symm ▸ ht)
      have hCut : d ≤ Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) := by
        exact le_of_not_gt (fun hbad => hn ⟨i,hst,hbad⟩)
      exact hCut.trans ((N.minShore_spec s t hst).2.2 U ht hs)
    · rintro h ⟨i,hs,hLt⟩
      have hSpec := N.minShore_spec s (i.castLE hk) hs
      have hK : (i.castLE hk).val < k := i.isLt
      exact (not_lt_of_ge (h _ ⟨i.castLE hk,hSpec.1,hK⟩ hSpec.2.1)) hLt
  simpa only [Machine.rootedCutPrefixCheck,← decide_not,hProp] using hcheck

private noncomputable def cutViolationAt : Machine :=
  let t := Machine.keepFrameContext
  let net := Machine.takeFramePayload
  let n := net.compose Machine.keepFrameContext
  let args := net.compose Machine.takeFramePayload
  let m := args.compose Machine.keepFrameContext
  let more := args.compose Machine.takeFramePayload
  let s := more.compose Machine.keepFrameContext
  let table := more.compose (Machine.takeFramePayload.compose Machine.takeFramePayload)
  let shore := (n.pairOutput (m.pairOutput (s.pairOutput (t.pairOutput table)))).compose Machine.minimumSinkShore
  (Machine.constantWord [true]).concatOutput shore

private theorem runs_cutViolationAt (N : Network) (s t : Vertex N) (d : ℚ) (hne : s ≠ t) :
    cutViolationAt.runs (frameWord (List.replicate t.val true) (N.rootedCutInput s d))
      (true :: setWord (N.minShore s t)) := by
  let tWord := List.replicate t.val true
  let sWord := List.replicate s.val true
  let nWord := List.replicate N.n true
  let mWord := List.replicate N.m true
  let bounds := frameWord (ratWord d) N.table
  let more := frameWord sWord bounds
  let args := frameWord mWord more
  let net := N.rootedCutInput s d
  let w := frameWord tWord net
  have ht := Machine.runs_keepFrameContext tWord net
  have hNet := Machine.runs_takeFramePayload tWord net
  have hn := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_keepFrameContext nWord args)
  have ha := Machine.runs_compose _ _ _ _ _ hNet (Machine.runs_takeFramePayload nWord args)
  have hm := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext mWord more)
  have hMore := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload mWord more)
  have hs := Machine.runs_compose _ _ _ _ _ hMore (Machine.runs_keepFrameContext sWord bounds)
  have hTbl := Machine.runs_compose _ _ _ _ _ hMore (Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload sWord bounds) (Machine.runs_takeFramePayload (ratWord d) N.table))
  have hArgs := Machine.runs_pairOutput _ _ w _ _ hn (Machine.runs_pairOutput _ _ w _ _ hm
    (Machine.runs_pairOutput _ _ w _ _ hs (Machine.runs_pairOutput _ _ w _ _ ht hTbl)))
  exact Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w [true])
    (Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_minimumSinkShore N s t hne))

noncomputable def _root_.BoundedWeights.Machine.rootedCutViolation : Machine :=
  Machine.rootedCutCheck.chooseQuery (Machine.constantWord [false])
    ((Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedFirst cutBelowAt cutViolationAt))

theorem _root_.BoundedWeights.Machine.runs_rootedCutViolation (N : Network) (s : Vertex N) (d : ℚ) :
    ((∀ U : Finset (Vertex N), U.Nonempty → s ∉ U → d ≤ Flow.directedCutValue N.tail N.head N.capacity U) ∧
      Machine.rootedCutViolation.runs (N.rootedCutInput s d) [false]) ∨
    ∃ U : Finset (Vertex N), U.Nonempty ∧ s ∉ U ∧ Flow.directedCutValue N.tail N.head N.capacity U < d ∧
      Machine.rootedCutViolation.runs (N.rootedCutInput s d) (true :: setWord U) := by
  let Lower := ∀ U : Finset (Vertex N), U.Nonempty → s ∉ U → d ≤ Flow.directedCutValue N.tail N.head N.capacity U
  let p (t : Vertex N) := decide (s ≠ t ∧ Flow.directedCutValue N.tail N.head N.capacity (N.minShore s t) < d)
  let w := N.rootedCutInput s d
  have hCheck := Machine.runs_rootedCutCheck N s d
  change Machine.rootedCutCheck.runs w [decide Lower] at hCheck
  by_cases h : Lower
  · refine Or.inl ⟨h,Machine.runs_chooseQuery _ _ _ hCheck (fun _ => Machine.runs_constantWord _ _) ?_⟩
    exact fun hb => (of_decide_eq_false hb h).elim
  · have hExists : ∃ t, p t = true := by
      by_contra! hn
      apply h
      apply (N.rootedCutLower_iff s d).mpr
      intro t hst
      exact le_of_not_gt (fun hLt => hn t (decide_eq_true ⟨hst,hLt⟩))
    have hSome : ((List.finRange N.n).find? p).isSome := by
      obtain ⟨t,ht⟩ := hExists
      exact List.find?_isSome.mpr ⟨t,List.mem_finRange _,ht⟩
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hSome
    have hHit := of_decide_eq_true (show p t = true from List.find?_some ht)
    obtain ⟨htU,hsU,_⟩ := N.minShore_spec s t hHit.1
    refine Or.inr ⟨N.minShore s t,⟨t,htU⟩,hsU,hHit.2,Machine.runs_chooseQuery _ _ _ hCheck ?_ ?_⟩
    · exact fun hb => (h (of_decide_eq_true hb)).elim
    · intro _
      have hFirst := Machine.runs_indexedFirst cutBelowAt cutViolationAt N.n w p (fun j => true :: setWord (N.minShore s j)) t
        (fun j => runs_cutBelowAt N s j d) (fun j hj => runs_cutViolationAt N s j d (of_decide_eq_true hj).1) ht
      exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _
        (Machine.runs_keepFrameContext _ _) (Machine.runs_identityWord w)) hFirst

end BoundedWeights.Flow
