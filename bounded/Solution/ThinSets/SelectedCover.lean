module

public import Solution.ThinSets.CoverSolutionMask
import Solution.Machines.BatchLength
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.MaskSortMachine
import Solution.Machines.FrameOperations
import Solution.Machines.SharedBatches
import Solution.Machines.WordTransforms

/-! Decode the selected shadow labels and write their canonical family encoding. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

structure SelectedCover where
  input : ThinInput
  q : ℚ
  chosen : Finset input.G.ShadowIndex
  active : ∀ i ∈ chosen, input.G.shadowActive input.T i

@[expose] def SelectedCover.word (p : SelectedCover) : Word :=
  frameWord (setWord p.chosen) (requestWord (p.input,p.q))

@[expose] def SelectedCover.family (p : SelectedCover) : Finset (Edges p.input.G) :=
  p.chosen.image (p.input.G.shadowPath p.input.T)

lemma SelectedCover.path_injective (p : SelectedCover) :
    (↑p.chosen : Set p.input.G.ShadowIndex).InjOn (p.input.G.shadowPath p.input.T) :=
  fun _ hi _ hj he => p.input.G.shadowActive_injective _ (p.active _ hi) (p.active _ hj) he

@[expose] def SelectedCover.table (p : SelectedCover) : Word := frameWord (setWord p.chosen) p.input.coverTableWord

def SelectedCover.tables : WordQuery SelectedCover.word SelectedCover.table :=
  let fields := WordQuery.id SelectedCover.word
  fields.left.pair (fields.right.right.pipe (coverTables.reindex SelectedCover.input))

private abbrev CoverLabel := (p : SelectedCover) × p.input.G.ShadowIndex

private def coverLabelInput (x : CoverLabel) : Word :=
  frameWord (List.replicate x.2.val true) x.1.table

private def candidateLabel : WordQuery coverLabelInput (fun x => (x.1.input.shadowRecord x.2)) :=
  let fields := WordQuery.id coverLabelInput
  tableShadow (A := CoverLabel) (a := fun x => x.1.input) (i := Sigma.snd) fields.right.right fields.left

private def chosenLabel : WordQuery coverLabelInput
    (fun x => if x.2 ∈ x.1.chosen then batchEntryWord (setWord (x.1.input.G.shadowPath x.1.input.T x.2)) else []) :=
  let fields := WordQuery.id coverLabelInput
  let selected := WordQuery.maskBit (A := CoverLabel) (n := fun x => x.1.input.G.n*x.1.input.G.n)
    (i := Sigma.snd) (mask := fun x => x.1.chosen) fields.left fields.right.left
  (selected.choose candidateLabel.left.frame (WordQuery.const coverLabelInput [])).castOutput fun _ => by
    simp only [decide_eq_true_eq]

private def SelectedCover.masks (p : SelectedCover) : List Word :=
  ((List.finRange (p.input.G.n*p.input.G.n)).filter (fun i => decide (i ∈ p.chosen))).map
    (fun i => setWord (p.input.G.shadowPath p.input.T i))

private def chosenMasks : WordQuery SelectedCover.word (fun p => wordBatch p.masks) :=
  let shared := SelectedCover.tables
  let n := tableShadowSize (A := SelectedCover) (a := SelectedCover.input) shared.right
  (WordQuery.indexed (n := fun x : SelectedCover => x.input.G.n*x.input.G.n) (dataWord := SelectedCover.table)
    (entry := fun x i => if i ∈ x.chosen then batchEntryWord (setWord (x.input.G.shadowPath x.input.T i)) else []) (n.pair shared)
    chosenLabel).castOutput fun p => by
      let f := fun i : p.input.G.ShadowIndex => setWord (p.input.G.shadowPath p.input.T i)
      have h (l : List p.input.G.ShadowIndex) :
          l.flatMap (fun i => if i ∈ p.chosen then batchEntryWord (f i) else []) =
            wordBatch ((l.filter (fun i => decide (i ∈ p.chosen))).map f) := by
        induction l with
        | nil => rfl
        | cons i l ih =>
          by_cases hi : i ∈ p.chosen <;> simp [wordBatch,hi,ih]
      simpa only [← List.ofFn_id,SelectedCover.masks,List.flatMap_def,List.map_ofFn,Function.comp_def,id_eq,f]
        using h (List.finRange (p.input.G.n*p.input.G.n))

private lemma masks_multiset (p : SelectedCover) : (↑p.masks : Multiset Word) = p.family.val.map setWord := by
  classical
  let f := fun i : p.input.G.ShadowIndex => setWord (p.input.G.shadowPath p.input.T i)
  have hn : p.masks.Nodup := by
    apply List.Nodup.map_on (l := (List.finRange (p.input.G.n*p.input.G.n)).filter (fun i => decide (i ∈ p.chosen)))
    · intro i hi j hj he
      have hi' := of_decide_eq_true (List.mem_filter.mp hi).2
      have hj' := of_decide_eq_true (List.mem_filter.mp hj).2
      exact p.path_injective hi' hj' (setWord_inj he)
    · exact (List.nodup_finRange _).sublist List.filter_sublist
  have hRight := p.family.nodup.map setWord_inj
  apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hn) hRight).mpr
  intro w
  simp only [SelectedCover.masks,SelectedCover.family,Multiset.mem_coe,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,Multiset.mem_map,Finset.mem_val,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,rfl⟩
  · rintro ⟨P,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩

private def sortedChosenMasks : WordQuery SelectedCover.word
    (fun p => wordBatch (@Multiset.sort Word (p.family.val.map setWord) (· ≤ ·)
      (fun _ _ => Classical.propDecidable _) inferInstance inferInstance inferInstance)) :=
  let width := tableEdgeSize (A := SelectedCover) (a := SelectedCover.input) SelectedCover.tables.right
  (width.pair chosenMasks).mapOutput Machine.sortMasks fun p => by
    have hw (w : Word) (h : w ∈ p.masks) : w.length = p.input.G.m := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact List.length_ofFn
    have h := Machine.runs_sortMasks p.input.G.m p.masks hw
    rwa [maskSort_eq_sort _ _ hw,masks_multiset] at h

def encodeSelectedFamily : WordQuery SelectedCover.word (fun p => familyWord p.family) :=
  let sorted := sortedChosenMasks
  let count := sorted.mapOutput Machine.batchLength (fun _ => Machine.runs_batchLength _)
  let body := sorted.mapOutput (Machine.batch Machine.identityWord) fun p => by
    let xs := @Multiset.sort Word (p.family.val.map setWord) (· ≤ ·)
      (fun _ _ => Classical.propDecidable _) inferInstance inferInstance inferInstance
    have h := Machine.runs_batch_map Machine.identityWord xs id id (fun w _ => Machine.runs_identityWord w)
    simpa only [List.map_id] using h
  (count.append body).castOutput fun _ => rfl

def chosenPrice : WordQuery SelectedCover.word (fun p => ratWord (p.input.G.familyPrice p.input.T p.family)) :=
  let shared := SelectedCover.tables
  let n := tableShadowSize (A := SelectedCover) (a := SelectedCover.input) shared.right
  let values := WordQuery.indexed (n := fun x : SelectedCover => x.input.G.n*x.input.G.n) (dataWord := SelectedCover.table)
    (entry := fun x i => ratWord (x.input.G.shadowPrice x.input.T (x.input.G.shadowPath x.input.T i)))
    (n.pair shared) candidateLabel.right.right
  (shared.left.pair values).mapOutput Machine.maskedSum fun p => by
    have h := Machine.runs_maskedSum p.chosen (fun i => p.input.G.shadowPrice p.input.T (p.input.G.shadowPath p.input.T i))
    simpa only [Graph.familyPrice,SelectedCover.family,Finset.sum_image p.path_injective,
      vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using h

end BoundedWeights.ThinInput
