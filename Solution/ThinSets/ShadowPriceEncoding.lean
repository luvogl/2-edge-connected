module

public import Solution.ThinSets.ShadowPathsEncoding
import Solution.Machines.MaskTests
import Solution.Machines.PositiveMinimum
import Solution.Machines.UnaryLookups

/-! Compute the least price among the links whose paths contain a candidate shadow. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

@[expose] def providerAmount (a : ThinInput) (P : Edges a.G) (e : E a.G) : ℚ :=
  if e ∈ a.G.providers a.T P then a.G.c e else 0

lemma providerAmount_pos {a : ThinInput} {P : Edges a.G} {e : E a.G} :
    0 < a.providerAmount P e ↔ e ∈ a.G.providers a.T P := by
  by_cases h : e ∈ a.G.providers a.T P
  · rw [providerAmount,ite_eq_left h]
    have hl := (mem_sdiff.mp (mem_filter.mp h).1).1
    have hn : a.G.c e ≠ 0 := fun he => (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact iff_of_true (lt_of_le_of_ne (a.G.nonneg e) hn.symm) h
  · simp [providerAmount,h]

private lemma shadowPrice_minimum (a : ThinInput) (P : Edges a.G) :
    (List.ofFn (a.providerAmount P)).foldl choosePositiveRat 0 = a.G.shadowPrice a.T P := by
  let amounts := List.ofFn (a.providerAmount P)
  let v := amounts.foldl choosePositiveRat 0
  rcases minimumPositiveRat_spec amounts 0 le_rfl with h | h
  · have hEmpty : ¬(a.G.providers a.T P).Nonempty := by
      rintro ⟨e,he⟩
      exact h.2 ⟨a.providerAmount P e,List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨e,rfl⟩),providerAmount_pos.mpr he⟩
    rw [show a.G.shadowPrice a.T P = 0 by simp only [Graph.shadowPrice,dite_eq_right hEmpty]]
    exact h.1
  · have hMember := (List.mem_cons.mp h.2.1).resolve_left h.1.ne'
    obtain ⟨e,he⟩ := List.mem_ofFn.mp hMember
    have hPos : 0 < a.providerAmount P e := he ▸ h.1
    have hProvider := providerAmount_pos.mp hPos
    have hCost : v = a.G.c e := he.symm.trans (ite_eq_left hProvider)
    have hLeast (f : E a.G) (hf : f ∈ a.G.providers a.T P) : a.G.c e ≤ a.G.c f := by
      have h' := h.2.2 (a.providerAmount P f) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨f,rfl⟩))
        (providerAmount_pos.mpr hf)
      change v ≤ a.providerAmount P f at h'
      rwa [show a.providerAmount P f = a.G.c f from ite_eq_left hf, hCost] at h'
    exact hCost.trans (a.G.shadowPrice_of_cheapest hProvider hLeast).symm

@[expose] def providerData (a : ThinInput) : Word :=
  frameWord (List.replicate a.G.m true)
    (frameWord (setWord a.T)
      (frameWord (vectorWord a.G.c) (wordBatch (List.ofFn fun e : E a.G => setWord (a.G.route a.T e)))))

def inputProviderData : WordQuery word providerData := edgeSize.pair (inputTree.pair (edgePrices.pair edgePathTable))

abbrev PriceRequest := (a : ThinInput) × Edges a.G

@[expose] def priceRequestWord (x : PriceRequest) : Word := frameWord (setWord x.2) (providerData x.1)

@[expose] def priceEntryInput (x : (t : PriceRequest) × E t.1.G) : Word :=
  frameWord (List.replicate x.2.val true) (priceRequestWord x.1)

def priceEntry : WordQuery priceEntryInput (fun x => ratWord (x.1.1.providerAmount x.1.2 x.2)) :=
  let parts := WordQuery.id priceEntryInput
  let e := parts.left
  let target := parts.right.left
  let dataWord := parts.right.right.right
  let tree := dataWord.left
  let costs := dataWord.right.left
  let paths := dataWord.right.right
  let path := e.batchLookup paths
  let inTree := e.maskBit tree
  let subset := (target.pair path).mapOutput Machine.subsetMask fun x =>
    Machine.runs_subsetMask x.1.2 (x.1.1.G.route x.1.1.T x.2)
  let price := (e.pair costs).mapOutput Machine.ratWordAt fun x => by
    have h := Machine.runs_ratWordAt (List.ofFn x.1.1.G.c) [] x.2.val (by simp)
    simpa only [vectorWord,List.append_nil,List.getElem_ofFn,Fin.eta] using h
  ((inTree.notBit.andBit subset).choose price (WordQuery.const priceEntryInput (ratWord 0))).castOutput fun x => by
    have h (he : x.2 ∉ x.1.1.T) (hSub : x.1.2 ⊆ x.1.1.G.route x.1.1.T x.2) :
        (if x.2 ∈ x.1.1.G.providers x.1.1.T x.1.2 then x.1.1.G.c x.2 else 0) = x.1.1.G.c x.2 := by
      by_cases hc : 0 < x.1.1.G.c x.2
      · have hp : x.2 ∈ x.1.1.G.providers x.1.1.T x.1.2 := mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hFree => hc.ne' (mem_filter.mp hFree).2⟩,he⟩,hSub⟩
        exact ite_eq_left hp
      · have hZero := le_antisymm (le_of_not_gt hc) (x.1.1.G.nonneg x.2)
        simp only [hZero,ite_self]
    by_cases he : x.2 ∈ x.1.1.T
    · have hNo : x.2 ∉ x.1.1.G.providers x.1.1.T x.1.2 := fun hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 he
      simp only [providerAmount,decide_eq_true he,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,ite_eq_right hNo]
    · by_cases hs : x.1.2 ⊆ x.1.1.G.route x.1.1.T x.2
      · simp only [providerAmount,decide_eq_false he,Bool.not_false,decide_eq_true hs,Bool.and_self,ite_true,h he hs]
      · have hNo : x.2 ∉ x.1.1.G.providers x.1.1.T x.1.2 := fun hm => hs (mem_filter.mp hm).2
        simp only [providerAmount,decide_eq_false he,Bool.not_false,decide_eq_false hs,
          Bool.and_false,Bool.false_eq_true,ite_false,ite_eq_right hNo]

set_option maxHeartbeats 800000 in
def priceByMask : WordQuery priceRequestWord (fun x => ratWord (x.1.G.shadowPrice x.1.T x.2)) :=
  let parts := WordQuery.id priceRequestWord
  let amounts := WordQuery.indexedFramed (n := fun x : PriceRequest => x.1.G.m) (dataWord := priceRequestWord)
    (entry := fun x e => ratWord (x.1.providerAmount x.2 e)) (parts.right.left.pair parts) priceEntry
  amounts.mapOutput Machine.minimumPositiveRat fun x => by
    have h := Machine.runs_minimumPositiveRat (List.ofFn (x.1.providerAmount x.2))
    simpa only [List.map_ofFn,Function.comp_def,shadowPrice_minimum] using h

end BoundedWeights.ThinInput
