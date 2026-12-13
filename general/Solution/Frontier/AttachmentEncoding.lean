module

public import Solution.Frontier.AttachmentNetwork
public import Solution.Frontier.TreeQueries
public import Solution.Optimization.VectorArithmetic
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.QueryOperations
import Solution.Machines.CountedWords
import Solution.Machines.IndexedBatches
import Solution.Machines.RecordProducts
import Solution.Machines.UnaryArithmetic
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Encode the rooted network for vertex-deletion augmentation. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure AttachmentInput where
  tree : TreeData
  terminals : Shore tree.G
  price : Guide tree.G

abbrev AttachmentInput.G (a : AttachmentInput) : Graph := a.tree.G
abbrev AttachmentInput.net (a : AttachmentInput) := attachmentNetwork a.tree.order a.terminals a.price

@[expose] def AttachmentInput.word (a : AttachmentInput) : Word :=
  frameWord a.tree.word (frameWord (setWord a.terminals) (vectorWord a.price))

@[expose] def AttachmentInput.lookup (a : AttachmentInput) : Word :=
  frameWord a.tree.lookup (frameWord (setWord a.terminals) (vectorWord a.price))

private def attachLookup : WordQuery AttachmentInput.word AttachmentInput.lookup :=
  let raw := WordQuery.id AttachmentInput.word
  (raw.left.withTreeTable (t := AttachmentInput.tree)).pair raw.right

private abbrev LabelJob := (a : AttachmentInput) × E a.G

private def labelJob (x : LabelJob) : Word := frameWord (ticks x.2) x.1.lookup

private def physicalRowWord (b : Bool) (x : LabelJob) : Word :=
    let a := (x.2,b)
    frameWord (natWord (attachmentTail x.1.tree.order (.inl a)).val)
      (frameWord (natWord (attachmentHead (.inl a)).val) (frameWord [true] (ratWord (x.1.price x.2))))

private def physicalRow (b : Bool) : WordQuery labelJob (physicalRowWord b) :=
  let raw := WordQuery.id labelJob
  let table := raw.right.left
  let g := table.left
  let ends := raw.left.endTicks (G := fun x : LabelJob => x.1.G) (e := fun x => x.2) g
  let w := raw.left.ratAt (n := fun x : LabelJob => x.1.G.m) (i := fun x => x.2) (values := fun x => x.1.price) raw.right.right.right
  match b with
  | false => ((table.treeAttachment (t := fun x : LabelJob => x.1.tree) ends.left ends.right).natValue).pair
      (ends.right.natValue.pair ((WordQuery.const labelJob [true]).pair w))
  | true => ((table.treeAttachment (t := fun x : LabelJob => x.1.tree) ends.right ends.left).natValue).pair
      (ends.left.natValue.pair ((WordQuery.const labelJob [true]).pair w))

private def bothDirections : WordQuery AttachmentInput.lookup (fun a =>
    wordBatch (List.ofFn fun i : Fin (a.G.m+a.G.m) => a.net.row (i.castAdd (a.G.n*a.G.n)))) :=
  let raw := WordQuery.id AttachmentInput.lookup
  let basis := (raw.left.left.edgeTicks (G := AttachmentInput.G)).pair raw
  let forward := basis.indexedFramed (dataWord := AttachmentInput.lookup)
    (entry := fun a i => physicalRowWord false ⟨a,i⟩) (physicalRow false)
  let reverse := basis.indexedFramed (dataWord := AttachmentInput.lookup)
    (entry := fun a i => physicalRowWord true ⟨a,i⟩) (physicalRow true)
  (forward.append reverse).castOutput fun a => by
    have he (j : Fin (a.G.m+a.G.m)) : attachmentIndex a.G (j.castAdd (a.G.n*a.G.n)) = .inl (a.G.bidirectedArc j) := by
      simp [attachmentIndex,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
    unfold wordBatch
    rw [← List.flatMap_append]
    congr 1
    have rows : (fun i : Fin (a.G.m+a.G.m) => a.net.row (i.castAdd (a.G.n*a.G.n))) =
        (fun a' : Arc a.G => frameWord (natWord (attachmentTail a.tree.order (.inl a')).val)
          (frameWord (natWord (attachmentHead (.inl a')).val) (frameWord [true] (ratWord (a.price a'.1))))) ∘ a.G.bidirectedArc := by
      funext i
      simp [RootedPurchaseNetwork.row,AttachmentInput.net,attachmentNetwork,Function.comp_def,he,attachmentEnabled,attachmentPrice]
    rw [rows,a.G.ofFn_bidirectedArc]
    rfl

private abbrev FreeJob := (a : AttachmentInput) × (V a.G × V a.G)

private def freeJob (x : FreeJob) : Word := frameWord (indexPairWord x.2) x.1.lookup

private lemma free_step_iff {α : Type} (T : RootOrder α) [DecidableEq α] (P : Finset α) (a b : α) :
    T.freeStep P a b ↔ T.before b a ∨ (T.before a b ∧ T.depth a + 1 = T.depth b ∧
      b ≠ T.root ∧ (a = T.root ∨ a ∉ P)) := by
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨rfl,hb,hp⟩
    exact ⟨(T.parent_of hb).1,(T.parent_of hb).2,hb,hp⟩
  · rintro ⟨hab,hd,hb,hp⟩
    obtain ⟨hp',hd'⟩ := T.parent_of hb
    exact ⟨T.eq_of_depth hab hp' (by omega),hb,hp⟩

private def freeFlag : WordQuery freeJob (fun x => [decide (x.1.tree.order.freeStep x.1.terminals x.2.1 x.2.2)]) :=
  let raw := WordQuery.id freeJob
  let a := raw.left.left
  let b := raw.left.right
  let table := raw.right.left
  let root : WordQuery freeJob (fun x => ticks x.1.tree.root) := table.right.left
  let up := table.treeBefore (t := fun x : FreeJob => x.1.tree) (u := fun x => x.2.2) (v := fun x => x.2.1) b a
  let below := table.treeBefore (t := fun x : FreeJob => x.1.tree) (u := fun x => x.2.1) (v := fun x => x.2.2) a b
  let da := (table.treePath (t := fun x : FreeJob => x.1.tree) (v := fun x => x.2.1) a).maskTicks.nextTicks.natValue
  let db := (table.treePath (t := fun x : FreeJob => x.1.tree) (v := fun x => x.2.2) b).maskTicks.natValue
  let br := (b.natValue.eqNat root.natValue).notBit
  let ar := (a.natValue.eqNat root.natValue).orBit
    ((a.maskBit (i := fun x : FreeJob => x.2.1) (mask := fun x => x.1.terminals) raw.right.right.left).notBit)
  (up.orBit (below.andBit ((da.eqNat db).andBit (br.andBit ar)))).castOutput fun x => by
    have hDepth : ((x.1.G.path x.1.tree.bought x.1.tree.root x.2.1).card + 1 =
        (x.1.G.path x.1.tree.bought x.1.tree.root x.2.2).card) ↔
        x.1.tree.order.depth x.2.1 + 1 = x.1.tree.order.depth x.2.2 := Iff.rfl
    simp only [hDepth,Fin.val_inj,← decide_not,← Bool.decide_and,← Bool.decide_or]
    congr 1
    exact decide_eq_decide.mpr (free_step_iff _ _ _ _).symm

private def freeRow : WordQuery freeJob (fun x =>
    frameWord (natWord x.2.1.val) (frameWord (natWord x.2.2.val)
      (frameWord [decide (x.1.tree.order.freeStep x.1.terminals x.2.1 x.2.2)] (ratWord 0)))) :=
  let raw := WordQuery.id freeJob
  raw.left.left.natValue.pair (raw.left.right.natValue.pair (freeFlag.pair (WordQuery.const freeJob (ratWord 0))))

private def treeSteps : WordQuery AttachmentInput.lookup (fun a =>
    wordBatch (List.ofFn fun i : Fin (a.G.n*a.G.n) => a.net.row (i.natAdd (a.G.m+a.G.m)))) :=
  let raw := WordQuery.id AttachmentInput.lookup
  let n := raw.left.left.vertexTicks (G := AttachmentInput.G)
  let pairs := n.mapOutput Machine.listIndexPairs (fun a => Machine.runs_listIndexPairs a.G.n)
  (raw.pair pairs).mapOutput (Machine.mapSharedRecords freeRow.frame.machine) fun a => by
    let row (p : V a.G × V a.G) := frameWord (natWord p.1.val) (frameWord (natWord p.2.val)
      (frameWord [decide (a.tree.order.freeStep a.terminals p.1 p.2)] (ratWord 0)))
    have h := Machine.runs_mapSharedRecords freeRow.frame.machine a.lookup (indexPairs a.G.n) indexPairWord
      (batchEntryWord ∘ row) (fun p _ => freeRow.frame.runs ⟨a,p⟩)
    have he (i : Fin (a.G.n*a.G.n)) : a.net.row (i.natAdd (a.G.m+a.G.m)) = row (finProdFinEquiv.symm i) := by
      simp [RootedPurchaseNetwork.row,AttachmentInput.net,attachmentNetwork,Function.comp_def,attachmentIndex,Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd,attachmentTail,attachmentHead,attachmentEnabled,attachmentPrice,row]
    simp only [he]
    have he' : (indexPairs a.G.n).map row = List.ofFn (row ∘ finProdFinEquiv.symm) := by
      rw [ofFn_prod]
      simp only [indexPairs,List.map_flatMap,List.map_map,← List.ofFn_id,List.map_ofFn,Function.comp_def]
      rfl
    have hRows : (indexPairs a.G.n).flatMap (batchEntryWord ∘ row) =
        wordBatch (List.ofFn (row ∘ finProdFinEquiv.symm)) := by
      unfold wordBatch
      rw [← he',List.flatMap_map]
      rfl
    rw [hRows] at h
    exact h

def attachmentRequest : WordQuery AttachmentInput.word (fun a => a.net.word) :=
  let table := attachLookup
  let n := table.left.left.vertexTicks (G := AttachmentInput.G)
  let m := table.left.left.edgeTicks (G := AttachmentInput.G)
  let n2 := (n.pair n).mapOutput Machine.repeatWord (fun a => Machine.runs_multiplyUnary a.G.n a.G.n)
  let total : WordQuery AttachmentInput.word (fun a => List.replicate ((a.G.m+a.G.m)+a.G.n*a.G.n) true) :=
    ((m.append m).append n2).castOutput fun a => by simp only [List.replicate_append_replicate]
  let args := table.left.right.left.natValue.pair (WordQuery.const AttachmentInput.word (ratWord (1 : ℤ)))
  let rows := (table.pipe bothDirections).append (table.pipe treeSteps)
  ((n.pair total).pair (args.pair rows)).castOutput fun a => by
    simp only [RootedPurchaseNetwork.word,AttachmentInput.net,attachmentNetwork,wordBatch,← List.flatMap_append]
    rw [← List.ofFn_fin_append]
    have hRows : Fin.append (fun i => a.net.row (i.castAdd (a.G.n*a.G.n)))
        (fun i => a.net.row (i.natAdd (a.G.m+a.G.m))) = (fun i => a.net.row i) := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; rw [Fin.append_left]
      · intro j; rw [Fin.append_right]
    let assemble (rows : Fin (a.G.m+a.G.m+a.G.n*a.G.n) → Word) : Word :=
      frameWord (frameWord (List.replicate a.G.n true) (List.replicate (a.G.m+a.G.m+a.G.n*a.G.n) true))
        (frameWord (frameWord (natWord a.tree.root.val) (ratWord (1 : ℤ))) (wordBatch (List.ofFn rows)))
    exact congrArg assemble hRows

end WeightedECSS.Frontier
