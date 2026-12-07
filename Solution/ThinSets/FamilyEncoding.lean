module

public import Solution.ThinSets.CoverEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FilterWords
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.MaskMinimum
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Data.List.Sort

/-! Encode the nonempty members of a disjoint mask table in lexicographic order. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

private local instance {n : ℕ} (A : Finset (Fin n)) (e : Fin n) : Decidable (firstSelected A e) := by
  unfold firstSelected
  infer_instance

@[expose] def coverFamily {G : Graph} {n : ℕ} (U : Fin n → Edges G) : Finset (Edges G) :=
  ((univ : Finset (Fin n)).image U).filter Finset.Nonempty

private def atMinimum {G : Graph} {n : ℕ} (U : Fin n → Edges G) (e : E G) : Edges G := by
  classical
  exact univ.biUnion fun i => if firstSelected (U i) e then U i else ∅

private lemma mem_atMinimum {G : Graph} {n : ℕ} (U : Fin n → Edges G) (e f : E G) :
    f ∈ atMinimum U e ↔ ∃ i, firstSelected (U i) e ∧ f ∈ U i := by
  classical
  simp only [atMinimum,mem_biUnion,mem_univ,true_and]
  apply exists_congr
  intro i
  by_cases hi : firstSelected (U i) e <;> simp [hi]

private lemma atMinimum_eq {G : Graph} {n : ℕ} {U : Fin n → Edges G}
    (h : ∀ a b, a ≠ b → Disjoint (U a) (U b)) {i : Fin n} {e : E G}
    (hi : firstSelected (U i) e) : atMinimum U e = U i := by
  ext f
  rw [mem_atMinimum]
  refine ⟨?_,fun hf => ⟨i,hi,hf⟩⟩
  rintro ⟨j,hj,hf⟩
  by_cases hij : i = j
  · exact hij ▸ hf
  · exact (disjoint_left.mp (h i j hij) hi.1 hj.1).elim

private lemma atMinimum_first {G : Graph} {n : ℕ} {U : Fin n → Edges G}
    (h : ∀ a b, a ≠ b → Disjoint (U a) (U b)) {e : E G} (he : (atMinimum U e).Nonempty) :
    firstSelected (atMinimum U e) e := by
  obtain ⟨f,hf⟩ := he
  obtain ⟨i,hi,_⟩ := (mem_atMinimum U e f).mp hf
  rwa [atMinimum_eq h hi]

private lemma minimum_lt_mask {G : Graph} {A B : Edges G} {a b : E G}
    (ha : firstSelected A a) (hb : firstSelected B b) (hab : b < a) :
    setWord A < setWord B := by
  apply List.lt_iff_exists.mpr
  right
  have h : b.val < (setWord A).length := by simp [setWord]
  have h' : b.val < (setWord B).length := by simp [setWord]
  refine ⟨b.val,h,h',?_,?_⟩
  · intro j hj
    let f : E G := ⟨j,hj.trans b.isLt⟩
    have hA : f ∉ A := fun hf => ha.2 ⟨f,hf,hj.trans hab⟩
    have hB : f ∉ B := fun hf => hb.2 ⟨f,hf,hj⟩
    simp only [setWord,List.getElem_ofFn,show (⟨j,_⟩ : E G) = f from rfl,hA,hB,decide_false]
  · have hA : b ∉ A := fun h => ha.2 ⟨b,h,hab⟩
    simp [setWord,hA,hb.1]

private lemma setWord_injective (G : Graph) : Function.Injective (@setWord G.m) := by
  intro A B h
  ext i
  have hi : i.val < (setWord A).length := by simp [setWord]
  have he := List.getElem_of_eq h hi
  simp only [setWord,List.getElem_ofFn,Fin.eta] at he
  exact decide_eq_decide.mp he

private def activeMinima {G : Graph} {n : ℕ} (U : Fin n → Edges G) : List (E G) :=
  (List.finRange G.m).reverse.filter fun e => (atMinimum U e).Nonempty

private def sortedMasks {G : Graph} (F : Finset (Edges G)) : List Word :=
  @Multiset.sort Word (F.val.map setWord) (· ≤ ·) (fun _ _ => Classical.propDecidable _)
    inferInstance inferInstance inferInstance

private lemma sorted_minima {G : Graph} {n : ℕ} (U : Fin n → Edges G)
    (h : ∀ a b, a ≠ b → Disjoint (U a) (U b)) :
    ((activeMinima U).map fun e => setWord (atMinimum U e)) = sortedMasks (coverFamily U) := by
  classical
  let l := (activeMinima U).map fun e => setWord (atMinimum U e)
  have hl : l.Pairwise (· < ·) := by
    have hd : (List.finRange G.m).reverse.Pairwise (fun a b => b < a) :=
      List.pairwise_reverse.mpr (List.pairwise_lt_finRange G.m)
    apply List.pairwise_map.mpr
    have hp : (activeMinima U).Pairwise (fun a b => b < a) :=
      hd.sublist (List.filter_sublist ..)
    apply hp.imp_of_mem
    intro a b ha hb hab
    exact minimum_lt_mask (atMinimum_first h (of_decide_eq_true (List.mem_filter.mp ha).2))
      (atMinimum_first h (of_decide_eq_true (List.mem_filter.mp hb).2)) hab
  have hn : l.Nodup := hl.imp ne_of_lt
  have hs : (sortedMasks (coverFamily U)).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [sortedMasks,Multiset.sort_eq]
    exact (coverFamily U).nodup.map (setWord_injective G)
  have hs' : (sortedMasks (coverFamily U)).Pairwise (· ≤ ·) := by
    exact @Multiset.pairwise_sort Word ((coverFamily U).val.map setWord) (· ≤ ·)
      (fun _ _ => Classical.propDecidable _) inferInstance inferInstance inferInstance
  apply List.Perm.eq_of_pairwise' (hl.imp le_of_lt) hs'
  apply (List.perm_ext_iff_of_nodup hn hs).mpr
  intro w
  rw [sortedMasks,Multiset.mem_sort,Multiset.mem_map]
  constructor
  · rintro hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    have hne := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨f,hf⟩ := hne
    obtain ⟨i,hi,_⟩ := (mem_atMinimum U e f).mp hf
    rw [atMinimum_eq h hi]
    have hi' : (U i).Nonempty := ⟨e,hi.1⟩
    exact ⟨U i,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hi'⟩,rfl⟩
  · rintro ⟨P,hP,rfl⟩
    change P ∈ coverFamily U at hP
    obtain ⟨hP,hne⟩ := mem_filter.mp hP
    obtain ⟨i,_,rfl⟩ := mem_image.mp hP
    let e := (U i).min' hne
    have he : firstSelected (U i) e :=
      ⟨min'_mem _ _,fun ⟨f,hf,hfe⟩ => (not_lt_of_ge (min'_le _ _ hf)) hfe⟩
    have heq := atMinimum_eq h he
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_finRange e),
      decide_eq_true (heq.symm ▸ hne)⟩,congrArg setWord heq⟩

private lemma any_mask {n : ℕ} (A : Finset (Fin n)) :
    (setWord A).any id = decide A.Nonempty := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp [setWord,Finset.Nonempty]

private noncomputable def matchMinimum : Machine :=
  let slot := Machine.keepFrameContext
  let query := Machine.takeFramePayload
  let bit := query.compose Machine.keepFrameContext
  let candidate := query.compose Machine.takeFramePayload
  let index := candidate.compose Machine.keepFrameContext
  let table := (candidate.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let mask := (slot.pairOutput table).compose Machine.batchAt
  ((index.pairOutput mask).compose Machine.firstSelectedBit).andQuery
    ((bit.pairOutput mask).compose Machine.bitAt)

private lemma runs_matchMinimum {G : Graph} {n : ℕ} (U : Fin n → Edges G) (e f : E G) (i : Fin n) :
    matchMinimum.runs (frameWord (List.replicate i.val true)
      (frameWord (List.replicate f.val true) (frameWord (List.replicate e.val true) (coverMaskTable U))))
      [decide (firstSelected (U i) e ∧ f ∈ U i)] := by
  let entries := List.ofFn fun i => setWord (U i)
  let candidate := frameWord (List.replicate e.val true) (coverMaskTable U)
  let query := frameWord (List.replicate f.val true) candidate
  let input := frameWord (List.replicate i.val true) query
  have hSlot := Machine.runs_keepFrameContext (List.replicate i.val true) query
  have hQuery := Machine.runs_takeFramePayload (List.replicate i.val true) query
  have hBit := Machine.runs_compose _ _ _ _ _ hQuery (Machine.runs_keepFrameContext (List.replicate f.val true) candidate)
  have hCandidate := Machine.runs_compose _ _ _ _ _ hQuery (Machine.runs_takeFramePayload (List.replicate f.val true) candidate)
  have hIndex := Machine.runs_compose _ _ _ _ _ hCandidate (Machine.runs_keepFrameContext (List.replicate e.val true) (coverMaskTable U))
  have hMasked := Machine.runs_compose _ _ _ _ _ hCandidate (Machine.runs_takeFramePayload (List.replicate e.val true) (coverMaskTable U))
  have hTable := Machine.runs_compose _ _ _ _ _ hMasked (Machine.runs_takeFramePayload (List.replicate n true) (wordBatch entries))
  have hAt := Machine.runs_batchAt entries i.val (by simp [entries])
  simp only [entries,List.getElem_ofFn,Fin.eta] at hAt
  have hMask := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hSlot hTable) hAt
  have hFirst := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hIndex hMask)
    (Machine.runs_firstSelectedBit (U i) e)
  have hRead := Machine.runs_bitAt (setWord (U i)) f.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hRead
  have hMember := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hBit hMask) hRead
  simpa only [matchMinimum,Bool.decide_and] using Machine.runs_andQuery _ _ hFirst hMember

private noncomputable def minimumMaskBit : Machine :=
  let count := ((Machine.takeFramePayload.compose Machine.takeFramePayload).compose Machine.keepFrameContext)
  (count.pairOutput Machine.identityWord).compose ((Machine.indexedBatch matchMinimum).compose Machine.anyBit)

private lemma runs_minimumMaskBit {G : Graph} {n : ℕ} (U : Fin n → Edges G) (e f : E G) :
    minimumMaskBit.runs (frameWord (List.replicate f.val true) (frameWord (List.replicate e.val true) (coverMaskTable U)))
      [decide (f ∈ atMinimum U e)] := by
  let candidate := frameWord (List.replicate e.val true) (coverMaskTable U)
  let input := frameWord (List.replicate f.val true) candidate
  let bits := List.ofFn fun i : Fin n => decide (firstSelected (U i) e ∧ f ∈ U i)
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (List.replicate f.val true) candidate)
    (Machine.runs_takeFramePayload (List.replicate e.val true) (coverMaskTable U))
  have hn := Machine.runs_compose _ _ _ _ _ hc
    (Machine.runs_keepFrameContext (List.replicate n true) (wordBatch (List.ofFn fun i => setWord (U i))))
  have hp := Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_identityWord input)
  have hb := Machine.runs_indexedBatch matchMinimum n input
    (fun i => [decide (firstSelected (U i) e ∧ f ∈ U i)]) (runs_matchMinimum U e f)
  rw [flatten_ofFn_singleton] at hb
  have ha := Machine.runs_anyBit bits
  have he : bits.any id = decide (f ∈ atMinimum U e) := by
    apply Bool.eq_iff_iff.mpr
    simp [bits,mem_atMinimum,decide_eq_true_eq]
  rw [he] at ha
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hb ha)

private noncomputable def minimumMask : Machine :=
  let index := Machine.keepFrameContext
  let payload := Machine.takeFramePayload
  let width := payload.compose Machine.keepFrameContext
  let table := payload.compose Machine.takeFramePayload
  (width.pairOutput (index.pairOutput table)).compose (Machine.indexedBatch minimumMaskBit)

private lemma runs_minimumMask {G : Graph} {n : ℕ} (U : Fin n → Edges G) (e : E G) :
    minimumMask.runs (frameWord (List.replicate e.val true) (frameWord (List.replicate G.m true) (coverMaskTable U)))
      (setWord (atMinimum U e)) := by
  let dataWord := frameWord (List.replicate G.m true) (coverMaskTable U)
  let input := frameWord (List.replicate e.val true) dataWord
  have hi := Machine.runs_keepFrameContext (List.replicate e.val true) dataWord
  have hp := Machine.runs_takeFramePayload (List.replicate e.val true) dataWord
  have hw := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_keepFrameContext (List.replicate G.m true) (coverMaskTable U))
  have ht := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_takeFramePayload (List.replicate G.m true) (coverMaskTable U))
  have h := Machine.runs_indexedBatch minimumMaskBit G.m (frameWord (List.replicate e.val true) (coverMaskTable U))
    (fun f => [decide (f ∈ atMinimum U e)]) (runs_minimumMaskBit U e)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hw (Machine.runs_pairOutput _ _ input _ _ hi ht)) h

private noncomputable def minimumBatch (query : Machine) : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedBatch (minimumMask.compose query))

private lemma runs_minimumBatch {G : Graph} {n : ℕ} (U : Fin n → Edges G) (query : Machine)
    (answer : E G → Word) (h : ∀ e, query.runs (setWord (atMinimum U e)) (answer e)) :
    (minimumBatch query).runs (frameWord (List.replicate G.m true) (coverMaskTable U))
      ((List.finRange G.m).flatMap answer) := by
  let payload := frameWord (List.replicate G.m true) (coverMaskTable U)
  have hp := Machine.runs_pairOutput _ _ payload _ _ (Machine.runs_keepFrameContext (List.replicate G.m true) (coverMaskTable U))
    (Machine.runs_identityWord payload)
  have hb := Machine.runs_indexedBatch (minimumMask.compose query) G.m payload answer
    (fun e => Machine.runs_compose _ _ _ _ _ (runs_minimumMask U e) (h e))
  rw [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map] at hb
  exact Machine.runs_compose _ _ _ _ _ hp hb

private noncomputable def familySize : Machine := (minimumBatch Machine.anyBit).compose Machine.countFlags
private noncomputable def reverseNonemptyMask : Machine := Machine.keepNonemptyMask.compose (Machine.reverseAppend [])
private noncomputable def familyBody : Machine := (minimumBatch reverseNonemptyMask).compose (Machine.reverseAppend [])

/-- Serialize a disjoint family canonically, dropping empty masks. -/
noncomputable def Machine.encodeCoverFamily : Machine := familySize.concatOutput familyBody

theorem Machine.runs_encodeCoverFamily {G : Graph} {n : ℕ} (U : Fin n → Edges G)
    (h : ∀ a b, a ≠ b → Disjoint (U a) (U b)) :
    Machine.encodeCoverFamily.runs (frameWord (List.replicate G.m true) (coverMaskTable U))
      (familyWord (coverFamily U)) := by
  let flags (e : E G) := decide (atMinimum U e).Nonempty
  let mask (e : E G) := setWord (atMinimum U e)
  let records := (activeMinima U).map mask
  have hs := sorted_minima U h
  change records = sortedMasks (coverFamily U) at hs
  have hFlags := runs_minimumBatch U Machine.anyBit (fun e => [flags e]) (fun e => by
    have ha := Machine.runs_anyBit (mask e)
    change Machine.anyBit.runs (mask e) [(setWord (atMinimum U e)).any id] at ha
    rw [any_mask] at ha
    exact ha)
  rw [← List.map_eq_flatMap] at hFlags
  have hCount := Machine.runs_countFlags ((List.finRange G.m).map flags)
  have hlen : ((List.finRange G.m).map flags).countP id = records.length := by
    simp only [List.countP_eq_length_filter,List.filter_map,Function.comp_def,id_eq,records,List.length_map,
      activeMinima,List.filter_reverse,List.length_reverse,flags]
  rw [hlen] at hCount
  have hSize := Machine.runs_compose _ _ _ _ _ hFlags hCount
  let out (e : E G) := if flags e then (mask e).reverse else []
  have hBatch := runs_minimumBatch U reverseNonemptyMask out (fun e => by
    have hf := Machine.runs_keepNonemptyMask (mask e)
    rw [any_mask] at hf
    have hr := Machine.runs_reverseAppend [] (if flags e then mask e else [])
    have he : (if flags e then mask e else []).reverse ++ [] = out e := by
      cases h : flags e <;> simp [out,h]
    rw [he] at hr
    exact Machine.runs_compose _ _ _ _ _ hf hr)
  have hr := Machine.runs_reverseAppend [] ((List.finRange G.m).flatMap out)
  have he : ((List.finRange G.m).flatMap out).reverse ++ [] = records.flatMap id := by
    rw [List.append_nil,List.reverse_flatMap]
    simp only [records,activeMinima,List.flatMap_map,id_eq,Function.comp_def]
    change ((List.finRange G.m).reverse.flatMap fun e => (out e).reverse) =
      ((List.finRange G.m).reverse.filter flags).flatMap mask
    generalize (List.finRange G.m).reverse = indices
    induction indices with
    | nil => rfl
    | cons e es ih =>
      cases h : flags e <;> simp [out,h,ih]
  rw [he] at hr
  have hBody := Machine.runs_compose _ _ _ _ _ hBatch hr
  change Machine.encodeCoverFamily.runs _ (listWord id (sortedMasks (coverFamily U)))
  rw [← hs]
  exact Machine.runs_concatOutput _ _ _ _ _ hSize hBody

end BoundedWeights
