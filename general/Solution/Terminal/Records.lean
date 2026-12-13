module

public import Solution.Machines.GuidePrefix
import Solution.Machines.BoundedIndices
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.GraphHeader
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Machines.WordQueries
import Mathlib.Tactic

/-! Read the self-delimiting demand and penalty fields of a terminal block. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

@[expose] def Graph.terminalRecord (G : Graph) (T : Terminal G) (v : Shore G) : Word :=
  setWord v ++ (natWord (T.demand v) ++
    (listWord (fun i => natWord i.val) (T.penalty v).coords ++ listWord setWord (T.penalty v).cuts))

def Machine.listCount : Machine := boundedBinaryIndexMachine.compose Machine.takeUnaryPrefix

theorem Machine.runs_listCount (n : ℕ) (body : Word) (h : n ≤ body.length) :
    Machine.listCount.runs (natWord n ++ body) (List.replicate n true) := by
  refine Machine.runs_compose _ _ _ _ _ (Machine.runs_boundedBinaryIndex n body h) ?_
  simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using Machine.runs_takeUnaryPrefix n body

private def skipCoordList : Machine :=
  (Machine.listCount.pairOutput Machine.dropNatWord).compose Machine.dropNatWords

private theorem list_length_le_flatMap {A : Type} (xs : List A) (enc : A → Word)
    (h : ∀ a ∈ xs, 0 < (enc a).length) : xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := h a List.mem_cons_self
    have hr := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem runs_skipCoordList (xs : List ℕ) (suffix : Word) :
    skipCoordList.runs (listWord natWord xs ++ suffix) suffix := by
  let body := xs.flatMap natWord ++ suffix
  have h := list_length_le_flatMap xs natWord (fun i _ => by simp [natWord])
  have hb : xs.length ≤ body.length := h.trans (by simp [body])
  have hRun := Machine.runs_dropNatWords xs suffix xs.length le_rfl
  have he : xs.drop xs.length = [] := by simp
  rw [he,List.flatMap_nil,List.nil_append] at hRun
  have hOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (natWord xs.length ++ body) _ _
    (Machine.runs_listCount xs.length body hb) (Machine.runs_dropNatWord xs.length body)) hRun
  simpa only [skipCoordList,body,listWord,List.append_assoc] using hOut

private def readMaskListWidth : Machine :=
  let width := Machine.keepFrameContext
  let raw := Machine.takeFramePayload
  let count := raw.compose Machine.listCount
  let width' := (count.pairOutput width).compose Machine.repeatWord
  width'.pairOutput (raw.compose Machine.dropNatWord)

private theorem flatMap_mask_length {n : ℕ} (xs : List (Finset (Fin n))) : (xs.flatMap setWord).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons,List.length_append,setWord,List.length_ofFn,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem runs_readMaskListWidth {n : ℕ} (hn : 0 < n) (xs : List (Finset (Fin n))) (suffix : Word) :
    readMaskListWidth.runs (frameWord (List.replicate n true) (listWord setWord xs ++ suffix))
      (frameWord (List.replicate (xs.length*n) true) (xs.flatMap setWord ++ suffix)) := by
  let width := List.replicate n true
  let body := xs.flatMap setWord ++ suffix
  let w := frameWord width (natWord xs.length ++ body)
  have hc : xs.length ≤ body.length := (list_length_le_flatMap xs setWord (fun _ _ => by simpa only [setWord,List.length_ofFn] using hn)).trans
    (by simp [body])
  have hRaw := Machine.runs_takeFramePayload width (natWord xs.length ++ body)
  have hN := Machine.runs_keepFrameContext width (natWord xs.length ++ body)
  have hC := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_listCount xs.length body hc)
  have hData := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_dropNatWord xs.length body)
  have hL := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hC hN)
    (Machine.runs_multiplyUnary xs.length n)
  have hOut := Machine.runs_pairOutput _ _ w _ _ hL hData
  simpa only [readMaskListWidth,width,w,body,listWord,List.append_assoc] using hOut

private def skipMaskList : Machine := readMaskListWidth.compose Machine.dropCountedPrefix

private theorem runs_skipMaskList {n : ℕ} (hn : 0 < n) (xs : List (Finset (Fin n))) (suffix : Word) :
    skipMaskList.runs (frameWord (List.replicate n true) (listWord setWord xs ++ suffix)) suffix := by
  have hSkip := Machine.runs_dropCountedPrefix (xs.flatMap setWord) suffix
  rw [flatMap_mask_length] at hSkip
  exact Machine.runs_compose _ _ _ _ _ (runs_readMaskListWidth hn xs suffix) hSkip

def Machine.dropTerminalRecord : Machine :=
  let n := Machine.keepFrameContext
  let afterMask := Machine.dropCountedPrefix
  let afterDemand := afterMask.compose Machine.dropNatWord
  let afterCoords := afterDemand.compose skipCoordList
  (n.pairOutput afterCoords).compose skipMaskList

theorem Machine.runs_dropTerminalRecord (G : Graph) (T : G.Terminal) (v : Shore G) (hn : 0 < G.n) (suffix : Word) :
    Machine.dropTerminalRecord.runs (frameWord (List.replicate G.n true) (G.terminalRecord T v ++ suffix)) suffix := by
  let coords := (T.penalty v).coords.map Fin.val
  let cuts := (T.penalty v).cuts
  let afterDemand := listWord natWord coords ++ (listWord setWord cuts ++ suffix)
  let afterMask := natWord (T.demand v) ++ afterDemand
  let w := frameWord (List.replicate G.n true) (setWord v ++ afterMask)
  have hCoords : listWord natWord coords = listWord (fun i => natWord i.val) (T.penalty v).coords := by
    simp only [coords,listWord,List.length_map,List.flatMap_map,Function.comp_def]
  have hw : w = frameWord (List.replicate G.n true) (G.terminalRecord T v ++ suffix) := by
    simp only [w,afterMask,afterDemand,Graph.terminalRecord,hCoords,List.append_assoc,cuts]
  have hm := Machine.runs_dropCountedPrefix (setWord v) afterMask
  simp only [setWord,List.length_ofFn] at hm
  have hDemand := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_dropNatWord (T.demand v) afterDemand)
  have hSkip := Machine.runs_compose _ _ _ _ _ hDemand (runs_skipCoordList coords (listWord setWord cuts ++ suffix))
  rw [← hw]
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _
    (Machine.runs_keepFrameContext (List.replicate G.n true) (setWord v ++ afterMask)) hSkip)
    (runs_skipMaskList hn cuts suffix)

end WeightedECSS
