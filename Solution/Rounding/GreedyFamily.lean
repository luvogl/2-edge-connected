module

public import Solution.Rounding.GreedyProviders
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.Framing
import Solution.Machines.MaskTests
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms
import Solution.ThinSets.ReferenceRecords
import Solution.ThinSets.Ratio

/-! Keep the original ordering when a greedy step removes covered references. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

private def decodeMask (n : ℕ) (w : Word) : Finset (Fin n) :=
  univ.filter fun i => w[i.val]? = some true

private lemma decode_setWord {n : ℕ} (P : Finset (Fin n)) : decodeMask n (setWord P) = P := by
  ext e
  have hi : e.val < (setWord P).length := by simp only [setWord,List.length_ofFn]; exact e.isLt
  change e ∈ (univ : Finset (Fin n)).filter (fun i => (setWord P)[i.val]? = some true) ↔ _
  rw [mem_filter,show e ∈ (univ : Finset (Fin n)) ↔ True from iff_true_intro (mem_univ e),
    true_and,List.getElem?_eq_getElem hi]
  simp only [setWord,List.getElem_ofFn,Fin.eta,Option.some.injEq,decide_eq_true_eq]

def orderedFamily {G : Graph} (U : Finset (Edges G)) : List (Edges G) :=
  (familyMasks U).map (decodeMask G.m)

lemma orderedFamily_mem {G : Graph} (U : Finset (Edges G)) (P : Edges G) :
    P ∈ orderedFamily U ↔ P ∈ U := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨S,hS,rfl⟩ := (mem_familyMasks U w).mp hw
    simpa only [decode_setWord] using hS
  · intro h
    exact List.mem_map.mpr ⟨setWord P,(mem_familyMasks U _).mpr ⟨P,h,rfl⟩,decode_setWord P⟩

lemma orderedFamily_toFinset {G : Graph} (U : Finset (Edges G)) : (orderedFamily U).toFinset = U := by
  ext P
  exact List.mem_toFinset.trans (orderedFamily_mem U P)

lemma orderedFamily_masks {G : Graph} (U : Finset (Edges G)) : (orderedFamily U).map setWord = familyMasks U := by
  rw [orderedFamily,List.map_map]
  calc
    _ = (familyMasks U).map id := by
      apply List.map_congr_left
      intro w hw
      obtain ⟨P,_,rfl⟩ := (mem_familyMasks U w).mp hw
      simp only [Function.comp_def,decode_setWord,id_eq]
    _ = _ := List.map_id _

lemma familyMasks_nodup {G : Graph} (U : Finset (Edges G)) : (familyMasks U).Nodup := by
  apply Multiset.coe_nodup.mp
  rw [familyMasks,Multiset.sort_eq]
  exact U.nodup.map setWord_inj

lemma orderedFamily_nodup {G : Graph} (U : Finset (Edges G)) : (orderedFamily U).Nodup := by
  apply List.Nodup.of_map
  rw [orderedFamily_masks]
  exact familyMasks_nodup U

lemma orderedFamily_filter {G : Graph} (U : Finset (Edges G)) (pred : Edges G → Prop) [DecidablePred pred] :
    ((orderedFamily U).filter (fun P => decide (pred P))).map setWord = familyMasks (U.filter pred) := by
  let lhs := ((orderedFamily U).filter (fun P => decide (pred P))).map setWord
  have hSub : lhs.Sublist (familyMasks U) := by
    rw [← orderedFamily_masks U]
    exact List.filter_sublist.map _
  have hPair (F : Finset (Edges G)) : (familyMasks F).Pairwise (· ≤ ·) :=
    @Multiset.pairwise_sort _ _ (· ≤ ·) (fun _ _ => Classical.propDecidable _) _ _ _
  apply List.Perm.eq_of_pairwise' ((hPair U).sublist hSub) (hPair (U.filter pred))
  apply (List.perm_ext_iff_of_nodup (hSub.nodup (familyMasks_nodup U)) (familyMasks_nodup _)).mpr
  intro w
  simp only [lhs,List.mem_map,List.mem_filter,orderedFamily_mem,decide_eq_true_eq,mem_familyMasks,mem_filter]

lemma orderedFamily_price {G : Graph} (U : Finset (Edges G)) (T : Edges G) :
    ((orderedFamily U).map (G.shadowPrice T)).sum = G.familyPrice T U := by
  simpa only [orderedFamily_toFinset,Graph.familyPrice] using
    (List.sum_toFinset (G.shadowPrice T) (orderedFamily_nodup U)).symm

namespace ThinInput

theorem runs_priceOrderedFamily (a : ThinInput) (F : Finset (Edges a.G)) :
    priceFamily.runs (frameWord (providerData a) (wordBatch (familyMasks F))) (ratWord (a.G.familyPrice a.T F)) := by
  simpa only [orderedFamily_masks,orderedFamily_price] using runs_priceFamily a (orderedFamily F)

theorem runs_buyOrderedFamily (a : ThinInput) (C : Finset (Edges a.G))
    (hC : ∀ P ∈ C, a.G.shadow a.T P) (hEdge : Nonempty (E a.G)) :
    ∃ buy : Edges a.G → E a.G,
      (∀ P ∈ C, buy P ∈ a.G.providers a.T P ∧ a.G.c (buy P) = a.G.shadowPrice a.T P) ∧
      buyFamily.runs (frameWord (providerData a) (wordBatch (familyMasks C))) (setWord (C.image buy)) := by
  obtain ⟨buy,hbuy,hRun⟩ := runs_buyFamily a (orderedFamily C) (fun P hP => (hC P ((orderedFamily_mem C P).mp hP)).2.2) hEdge
  exact ⟨buy,fun P hP => hbuy P ((orderedFamily_mem C P).mpr hP),
    by simpa only [orderedFamily_masks,orderedFamily_toFinset] using hRun⟩

end ThinInput

private def keepUncovered : Machine :=
  let keep := Machine.subsetMask.negateBit
  keep.runWhen (Machine.keepFrameContext.compose Machine.frameEntry)

private lemma runs_keepUncovered {G : Graph} (P A : Edges G) :
    keepUncovered.runs (frameWord (setWord P) (setWord A))
      (if P ⊆ A then [] else batchEntryWord (setWord P)) := by
  have ht := Machine.runs_negateBit _ (Machine.runs_subsetMask P A)
  have h := Machine.runs_runWhen _ _ ht (fun _ => Machine.runs_compose _ _ _ _ _
    (Machine.runs_keepFrameContext (setWord P) (setWord A))
    (by simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (setWord P)))
  by_cases hp : P ⊆ A <;> simpa [hp,keepUncovered,batchEntryWord] using h

def Machine.keepUncoveredFamily : Machine := Machine.mapSharedRecords keepUncovered

theorem Machine.runs_keepUncoveredFamily {G : Graph} (U C : Finset (Edges G)) :
    Machine.keepUncoveredFamily.runs (frameWord (setWord (C.biUnion id)) (wordBatch (familyMasks U)))
      (wordBatch (familyMasks (U \ G.drop U C))) := by
  let A := C.biUnion id
  let f (P : Edges G) := if P ⊆ A then [] else batchEntryWord (setWord P)
  have h := Machine.runs_mapSharedRecords keepUncovered (setWord A) (orderedFamily U) setWord f
    (fun P _ => runs_keepUncovered P A)
  have hList (xs : List (Edges G)) : xs.flatMap f =
      wordBatch ((xs.filter (fun P => decide (¬ P ⊆ A))).map setWord) := by
    induction xs with
    | nil => rfl
    | cons P xs ih =>
      by_cases hp : P ⊆ A <;> simp [f,hp,ih,wordBatch]
  rw [orderedFamily_masks,hList,orderedFamily_filter] at h
  have he : U.filter (fun P => ¬ P ⊆ A) = U \ G.drop U C := by
    ext P
    simp only [mem_filter,mem_sdiff,drop_spec,A]
    tauto
  rwa [he] at h

end BoundedWeights
