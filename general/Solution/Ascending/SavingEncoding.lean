module

public import Solution.Ascending.ClimbInput
public import Solution.Ascending.SavingPlan
import Solution.Ascending.BandChildCount
import Solution.Ascending.EligibilityEncoding
import all Solution.Graph.DenseComponentEncoding
import Solution.Graph.ShoreMaskEncoding
import Solution.Machines.NaturalRemainder
import Solution.Optimization.RationalQueries
import Solution.Terminal.ReplayActions
import Mathlib.Tactic

/-! Compute the two saving families and compare their upper-priced weights. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private abbrev PlanBand := (x : AscendingInput) × Fin x.p.count
private abbrev PlanVertex := (b : PlanBand) × V b.1.G

private def planBandWord (b : PlanBand) : Word :=
  frameWord (List.replicate b.2.val true) b.1.context

private def planVertexWord (v : PlanVertex) : Word :=
  frameWord (List.replicate v.2.val true) (planBandWord v.1)

private abbrev PlanVertex.input (v : PlanVertex) := v.1.1
private abbrev PlanVertex.idx (v : PlanVertex) := v.1.2.val
private abbrev PlanVertex.parent (v : PlanVertex) := v.input.climb.partAt (v.idx+1) v.2
private abbrev PlanVertex.child (v : PlanVertex) := v.input.climb.partAt v.idx v.2

private def vertexContext : WordQuery planVertexWord (fun v => v.input.context) :=
  (WordQuery.id planVertexWord).right.right

private def parentRow : WordQuery planVertexWord (fun v => v.input.climb.bandRow (v.idx+1)) :=
  let x := vertexContext
  let raw := WordQuery.id planVertexWord
  let next : WordQuery planVertexWord (fun v => List.replicate (v.idx+1) true) :=
    WordQuery.nextTicks (k := PlanVertex.idx) raw.right.left
  (x.climbRows (x := PlanVertex.input)).bandRowAt
    (G := fun v : PlanVertex => v.input.G) (a := fun v : PlanVertex => v.input.climb)
    (count := fun v : PlanVertex => v.input.p.count+1)
    (j := fun v : PlanVertex => v.idx+1) (fun v => Nat.add_lt_add_right v.1.2.isLt 1) next

private def childRow : WordQuery planVertexWord (fun v => v.input.climb.bandRow v.idx) :=
  let raw := WordQuery.id planVertexWord
  (vertexContext.climbRows (x := PlanVertex.input)).bandRowAt
    (fun v => v.1.2.isLt.trans (Nat.lt_succ_self _)) raw.right.left

private def parentMask : WordQuery planVertexWord (fun v => setWord v.parent) :=
  parentRow.bandPartAt (v := fun v : PlanVertex => v.2) (WordQuery.id planVertexWord).left

private def childMask : WordQuery planVertexWord (fun v => setWord v.child) :=
  childRow.bandPartAt (v := fun v : PlanVertex => v.2) (WordQuery.id planVertexWord).left

private def childCount : WordQuery planVertexWord (fun v => natWord (v.input.climb.kids v.idx v.parent).card) :=
  ((vertexContext.climbGraph (x := PlanVertex.input)).pair (childRow.pair parentMask)).mapOutput
    Machine.bandChildCount (fun v => Machine.runs_bandChildCount v.input.climb v.idx v.parent)

private def largeBit : WordQuery planVertexWord (fun v => [decide (v.input.climb.large v.idx v.parent)]) :=
  ((WordQuery.const planVertexWord (natWord largeL)).compareNat childCount).castOutput fun v => by
    congr 1
    exact decide_eq_decide.mpr (and_iff_right (v.input.climb.partAt_mem _ _)).symm

private def eligibleBit : WordQuery planVertexWord (fun v => [decide (v.input.climb.eligibleChild v.idx v.child)]) :=
  let graph := vertexContext.climbGraph (x := PlanVertex.input)
  let guide := vertexContext.climbGuide (x := PlanVertex.input)
  (graph.pair (guide.pair (childMask.pair (childRow.left.pair parentRow.left)))).mapOutput
    Machine.childEligible (fun v => Machine.runs_childEligible v.input.climb v.input.g rfl v.idx v.child)

private def receiverBit : WordQuery planVertexWord (fun v => [decide (v.input.climb.receiverAlong v.idx v.2)]) :=
  (largeBit.andBit eligibleBit).castOutput fun v => by
    simp only [← Bool.decide_and,Climb.receiverAlong]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private abbrev ReceiverJob := (v : PlanVertex) × Fin v.input.p.count

private def receiverJobWord (j : ReceiverJob) : Word :=
  frameWord (List.replicate j.2.val true) (planVertexWord j.1)

private def laterReceiverBit : WordQuery receiverJobWord
    (fun j => [decide (j.1.idx < j.2.val ∧ j.1.input.climb.receiverAlong j.2.val j.1.2)]) :=
  let raw := WordQuery.id receiverJobWord
  let compare := raw.right.right.left.natValue.compareNat raw.left.natValue
  let keyed := raw.right.left.pair (raw.left.pair raw.right.right.right)
  let current (j : ReceiverJob) : PlanVertex := ⟨⟨j.1.input,j.2⟩,j.1.2⟩
  let receives := keyed.pipe (receiverBit.reindex current)
  (compare.andBit receives).castOutput fun _ => by
    rw [← Bool.decide_and]

private def oddReceiverBit : WordQuery planVertexWord (fun v => [v.input.climb.receiverColor v.idx v.2]) :=
  let raw := WordQuery.id planVertexWord
  let ticks := vertexContext.climbCount (x := PlanVertex.input)
  let mask : WordQuery planVertexWord (fun v => setWord (v.input.climb.receiverTail v.idx v.2)) :=
    (ticks.pair raw).writeMask (n := fun v => v.input.p.count) (dataWord := planVertexWord)
      (p := fun v k => v.idx < k.val ∧ v.input.climb.receiverAlong k.val v.2) laterReceiverBit
  let count := mask.maskCard (n := fun v : PlanVertex => v.input.p.count)
    (S := fun v : PlanVertex => v.input.climb.receiverTail v.idx v.2)
  let rem : WordQuery planVertexWord (fun v => natWord ((v.input.climb.receiverTail v.idx v.2).card % 2)) :=
    (count.pair (WordQuery.const planVertexWord (natWord 2))).mapOutput Machine.naturalRemainder fun v =>
      Machine.runs_naturalRemainder (v.input.climb.receiverTail v.idx v.2).card 2 (by decide)
  rem.eqNat (a := fun v : PlanVertex => (v.input.climb.receiverTail v.idx v.2).card % 2)
    (b := fun _ => 1) (WordQuery.const planVertexWord (natWord 1))

private def canonical (v : PlanVertex) : Prop :=
  v.input.G.componentRoot (univ \ v.input.climb.rest (v.idx+1)) v.2 = v.2

private def canonicalBit : WordQuery planVertexWord (fun v => [decide (canonical v)]) :=
  let idx := (WordQuery.id planVertexWord).left
  let root : WordQuery planVertexWord
      (fun v => List.replicate (v.input.G.componentRoot (univ \ v.input.climb.rest (v.idx+1)) v.2).val true) :=
    parentMask.mapOutput Machine.minimumMaskIndex (fun v =>
      Machine.runs_minimumMaskIndex _ (v.input.G.component_nonempty_at _ _))
  (root.natValue.eqNat idx.natValue).castOutput fun v => by
    simp only [canonical,Fin.val_inj]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def saves (c : Bool) (v : PlanVertex) : Prop :=
  canonical v ∧ v.input.climb.large v.idx v.parent ∧ v.input.climb.receiverColor v.idx v.2 = c

private def savesBit (c : Bool) : WordQuery planVertexWord (fun v => [decide (saves c v)]) :=
  let color : WordQuery planVertexWord (fun v => [decide (v.input.climb.receiverColor v.idx v.2 = c)]) :=
    if h : c then oddReceiverBit.castOutput (fun v => by rw [show c = true from h]; simp) else
      oddReceiverBit.notBit.castOutput (fun v => by
        have he : c = false := Bool.eq_false_iff.mpr h
        rw [he]
        cases v.input.climb.receiverColor v.idx v.2 <;> decide)
  (canonicalBit.andBit (largeBit.andBit color)).castOutput fun v => by
      simp only [← Bool.decide_and,saves]
      congr 1
      exact decide_eq_decide.mpr Iff.rfl

private theorem saving_representatives (b : PlanBand) (c : Bool) (C : Shore b.1.G) :
    C ∈ b.1.climb.savingColor c b.2.val ↔
      ∃ u : V b.1.G, saves c ⟨b,u⟩ ∧ b.1.climb.partAt (b.2.val+1) u = C := by
  let a := b.1.climb
  let F := (univ : Edges b.1.G) \ a.rest (b.2.val+1)
  constructor
  · intro h
    have hC := (mem_filter.mp h).1
    obtain ⟨v,hv⟩ := b.1.G.components_nonempty F hC
    let u := b.1.G.componentRoot F v
    have hu : u ∈ C := (a.partAt_eq hC hv) ▸ b.1.G.componentRoot_mem F v
    have hFixed : b.1.G.componentRoot F u = u :=
      (componentRoot_fixed_iff _ _ _).mpr (b.1.G.componentRoot_mem_roots F v)
    have he := a.partAt_eq hC hu
    obtain ⟨hLarge,hColor⟩ := (a.mem_savingColor_iff b.1.valid hu).mp h
    refine ⟨u,⟨hFixed,?_,hColor⟩,he⟩
    change a.large b.2.val (a.partAt (b.2.val+1) u)
    rw [he]
    exact hLarge
  · rintro ⟨u,⟨_,hLarge,hColor⟩,rfl⟩
    exact (a.mem_savingColor_iff b.1.valid (a.partAt_self_mem _ _)).mpr ⟨hLarge,hColor⟩

private theorem representatives_injective (b : PlanBand) (c : Bool) :
    Set.InjOn (b.1.climb.partAt (b.2.val+1)) {u | saves c ⟨b,u⟩} := by
  intro u hu v hv he
  let F := (univ : Edges b.1.G) \ b.1.climb.rest (b.2.val+1)
  have hr := (b.1.G.componentRoot_eq_iff F u v).mpr ((b.1.G.component_eq_iff F u v).mp he)
  exact (show b.1.G.componentRoot F u = u from hu.1).symm.trans
    (hr.trans (show b.1.G.componentRoot F v = v from hv.1))

private def savingFamily (c : Bool) : WordQuery planBandWord (fun b => familyWord (b.1.climb.savingColor c b.2.val)) :=
  let raw := WordQuery.id planBandWord
  let width := (raw.right.climbGraph (x := fun b : PlanBand => b.1)).vertexTicks (G := fun b : PlanBand => b.1.G)
  let entry := ((savesBit c).choose parentMask.frame (WordQuery.const planVertexWord [])).castOutput
    (right := fun v => if saves c v then batchEntryWord (setWord v.parent) else [])
    (fun v => by by_cases h : saves c v <;> simp [h])
  (width.pair raw).representedFamily (p := fun b u => saves c ⟨b,u⟩)
    (s := fun b => b.1.climb.partAt (b.2.val+1)) width entry
    (fun b C => saving_representatives b c C) (fun b => representatives_injective b c)

private def sumRationalEntries {T : Type} {input data : T → Word} {n : T → ℕ} (f : (t : T) → Fin (n t) → ℚ)
    (jobs : WordQuery input (fun t => frameWord (List.replicate (n t) true) (data t)))
    (entry : WordQuery (fun j : (t : T) × Fin (n t) => frameWord (List.replicate j.2.val true) (data j.1))
      (fun j => ratWord (f j.1 j.2))) : WordQuery input (fun t => ratWord (∑ i, f t i)) :=
  (jobs.indexedFramed entry).mapOutput Machine.sumRat fun t => by
    simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using Machine.runs_sumRat (List.ofFn (f t))

private def vertexWeight (c : Bool) (v : PlanVertex) : ℚ :=
  if saves c v then (v.input.climb.kids v.idx v.parent).card - (1 : ℚ) else 0

private def vertexWeightQuery (c : Bool) : WordQuery planVertexWord (fun v => ratWord (vertexWeight c v)) :=
  let adjusted := childCount.ratNaturals.subRat (WordQuery.const planVertexWord (ratWord 1))
  ((savesBit c).choose adjusted (WordQuery.const planVertexWord (ratWord 0))).castOutput fun v => by
    by_cases h : saves c v <;> simp [h,vertexWeight]

private theorem saving_band_weight (b : PlanBand) (c : Bool) :
    (∑ u : V b.1.G, vertexWeight c (⟨b,u⟩ : PlanVertex)) =
      ∑ C ∈ b.1.climb.savingColor c b.2.val, (((b.1.climb.kids b.2.val C).card - 1 : ℕ) : ℚ) := by
  let a := b.1.climb
  let r (u : V b.1.G) := a.partAt (b.2.val+1) u
  let P := (univ : Shore b.1.G).filter fun u => saves c (⟨b,u⟩ : PlanVertex)
  have hImage : P.image r = a.savingColor c b.2.val := by
    ext C
    simp only [P,mem_image,mem_filter,mem_univ,true_and]
    exact (saving_representatives b c C).symm
  have hInj : Set.InjOn r (P : Set (V b.1.G)) := fun u hu v hv he =>
    representatives_injective b c ((mem_filter.mp hu).2) ((mem_filter.mp hv).2) he
  rw [← hImage,sum_image hInj]
  unfold vertexWeight
  rw [← sum_filter]
  apply sum_congr rfl
  intro u hu
  have hl := (mem_filter.mp hu).2.2.1.2
  have hPos : 1 ≤ (a.kids b.2.val (r u)).card := by
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le largeL) hl)
  rw [Nat.cast_sub hPos,Nat.cast_one]

private def bandWeight (b : PlanBand) (c : Bool) : ℚ :=
  ∑ C ∈ b.1.climb.savingColor c b.2.val, b.1.p.top b.2.val * ((b.1.climb.kids b.2.val C).card - 1 : ℕ)

private def bandWeightQuery (c : Bool) : WordQuery planBandWord (fun b => ratWord (bandWeight b c)) :=
  let raw := WordQuery.id planBandWord
  let width := (raw.right.climbGraph (x := fun b : PlanBand => b.1)).vertexTicks (G := fun b : PlanBand => b.1.G)
  let top := (raw.right.climbTop (x := fun b : PlanBand => b.1)) raw.left
  let sum := sumRationalEntries (fun b (u : V b.1.G) => vertexWeight c (⟨b,u⟩ : PlanVertex))
    (width.pair raw) (vertexWeightQuery c)
  (top.mulRat sum).castOutput fun b => by
    rw [saving_band_weight b c,bandWeight,mul_sum]

private def scoreQuery (c : Bool) : WordQuery AscendingInput.context (fun x => ratWord (x.climb.savingWeight c)) :=
  let raw := WordQuery.id AscendingInput.context
  (sumRationalEntries (fun x j => bandWeight ⟨x,j⟩ c)
    ((raw.climbCount (x := id)).pair raw) (bandWeightQuery c)).castOutput fun x => by
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => ∑ C ∈ x.climb.savingColor c i,
      x.p.top i * ((x.climb.kids i C).card - 1 : ℕ)) x.p.count

private def familiesQuery (c : Bool) : WordQuery AscendingInput.context
    (fun x => wordBatch (List.ofFn fun i : Fin x.p.count => familyWord (x.climb.savingColor c i.val))) :=
  let raw := WordQuery.id AscendingInput.context
  ((raw.climbCount (x := id)).pair raw).indexedFramed (savingFamily c)

@[expose] def AscendingInput.savingTable (x : AscendingInput) : Word :=
  wordBatch (List.ofFn fun i : Fin x.p.count => familyWord (x.climb.savingColor x.climb.savingSide i.val))

def savingFamilies : WordQuery AscendingInput.context AscendingInput.savingTable :=
  ((scoreQuery false).lessRat (scoreQuery true)).choose (familiesQuery true) (familiesQuery false) |>.castOutput fun x => by
    unfold AscendingInput.savingTable Climb.savingSide
    by_cases h : x.climb.savingWeight false < x.climb.savingWeight true <;> simp [h]

end WeightedECSS
