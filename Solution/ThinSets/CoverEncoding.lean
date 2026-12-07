module

public import Solution.ThinSets.UpwardEncoding
public import Solution.Machines.IndexedBatches
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.MaskSelection
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Encode the disjoint-cover scan as fixed-width updates to a table of masks. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def coverPathContext (G : Graph) (T : Edges G) (r : V G) : Word :=
  frameWord (List.replicate G.n true) (wordBatch (List.ofFn fun v : V G => setWord (G.path T r v)))

@[expose] def coverMaskTable {G : Graph} {n : ℕ} (U : Fin n → Edges G) : Word :=
  frameWord (List.replicate n true) (wordBatch (List.ofFn fun a => setWord (U a)))

@[expose] def coverMemory {G : Graph} {n : ℕ} (T : Edges G) (r : V G) (U : Fin n → Edges G) : Word :=
  frameWord (coverPathContext G T r) (coverMaskTable U)

private noncomputable def trimPairStep : Machine :=
  let context := Machine.keepFrameContext.compose Machine.keepFrameContext
  let width := context.compose Machine.keepFrameContext
  let paths := context.compose Machine.takeFramePayload
  let masks := Machine.keepFrameContext.compose Machine.takeFramePayload
  let table := masks.compose Machine.takeFramePayload
  let count := masks.compose Machine.keepFrameContext
  let indices := Machine.takeFramePayload
  let a := indices.compose Machine.keepFrameContext
  let b := indices.compose Machine.takeFramePayload
  let same := (indices.compose Machine.contextUnaryField).equalUnaryQuery (b.compose (Machine.reverseAppend [false]))
  let oldA := (a.pairOutput table).compose Machine.batchAt
  let oldB := (b.pairOutput table).compose Machine.batchAt
  let diff := Machine.zipMasks (fun x y => x && !y)
  let diffA := (oldA.pairOutput oldB).compose diff
  let diffB := (oldB.pairOutput oldA).compose diff
  let upwardA := (width.pairOutput (paths.pairOutput diffA)).compose Machine.upwardMask
  let newA := Machine.selectMaskQuery (same.negateBit.andQuery upwardA) diffA oldA
  let newB := Machine.selectMaskQuery (same.negateBit.andQuery upwardA.negateBit) diffB oldB
  let first := (a.pairOutput (newA.pairOutput masks)).compose Machine.replaceMaskAt
  let second := (b.pairOutput (newB.pairOutput (count.pairOutput first))).compose Machine.replaceMaskAt
  context.pairOutput (count.pairOutput second)

private lemma table_update {G : Graph} {n : ℕ} (U : Fin n → Edges G) (a : Fin n) (M : Edges G) :
    (List.ofFn fun i => setWord (U i)).set a.val (setWord M) =
      List.ofFn (fun i => setWord (Function.update U a M i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_set,List.getElem_ofFn]
    by_cases h : a.val = i
    · have he : (⟨i,by simpa using hj⟩ : Fin n) = a := Fin.ext h.symm
      simp [h,he]
    · have he : (⟨i,by simpa using hj⟩ : Fin n) ≠ a := fun h' => h (congrArg Fin.val h').symm
      simp [h,he]

private lemma runs_trimPairStep (G : Graph) (T : Edges G) (hT : G.tree T) (r : V G) {n : ℕ}
    (U : Fin n → Edges G) (a b : Fin n) :
    trimPairStep.runs (frameWord (coverMemory T r U) (indexPairWord (a,b)))
      (coverMemory T r (if a = b then U else G.trimCoverPair T r U (a,b))) := by
  classical
  let context := coverPathContext G T r
  let count := List.replicate n true
  let entries := List.ofFn fun i => setWord (U i)
  let table := wordBatch entries
  let masks := coverMaskTable U
  let state := coverMemory T r U
  let record := indexPairWord (a,b)
  let input := frameWord state record
  let ua := List.replicate a.val true
  let ub := List.replicate b.val true
  let width := List.replicate G.n true
  let paths := wordBatch (List.ofFn fun v : V G => setWord (G.path T r v))
  have hs := Machine.runs_keepFrameContext state record
  have hc := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext context masks)
  have hw := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_keepFrameContext width paths)
  have hPaths := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload width paths)
  have hMasks := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload context masks)
  have hTable := Machine.runs_compose _ _ _ _ _ hMasks (Machine.runs_takeFramePayload count table)
  have hCount := Machine.runs_compose _ _ _ _ _ hMasks (Machine.runs_keepFrameContext count table)
  have hI := Machine.runs_takeFramePayload state record
  have hA := Machine.runs_compose _ _ _ _ _ hI (Machine.runs_keepFrameContext ua ub)
  have hB := Machine.runs_compose _ _ _ _ _ hI (Machine.runs_takeFramePayload ua ub)
  have hAtom := Machine.runs_compose _ _ _ _ _ hI (Machine.runs_contextUnaryField a.val ub)
  have hBtom := Machine.runs_reverseAppend [false] ub
  simp only [ub,List.reverse_replicate] at hBtom
  change (Machine.reverseAppend [false]).runs ub (unaryIndexWord b.val) at hBtom
  have hSame := Machine.runs_equalUnaryQuery _ _ hAtom (Machine.runs_compose _ _ _ _ _ hB hBtom)
  simp only [Fin.val_inj] at hSame
  have hDiffers := Machine.runs_negateBit _ hSame
  have hAl := Machine.runs_batchAt entries a.val (by simp [entries])
  have hBl := Machine.runs_batchAt entries b.val (by simp [entries])
  simp only [entries,List.getElem_ofFn,Fin.eta] at hAl hBl
  have hOldA := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hA hTable) hAl
  have hOldB := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hB hTable) hBl
  have hZip (A B : Edges G) := Machine.runs_zipMasks (fun x y => x && !y) (setWord A) (setWord B)
    (by simp [setWord])
  have hz (A B : Edges G) : List.zipWith (fun x y => x && !y) (setWord A) (setWord B) = setWord (A \ B) :=
    zipMasks_setWord _ A B _ (fun e => by simp [mem_sdiff,Bool.decide_and])
  have hDiffA := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hOldA hOldB) (hZip (U a) (U b))
  have hDiffB := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hOldB hOldA) (hZip (U b) (U a))
  rw [hz] at hDiffA hDiffB
  have hUp := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hw
    (Machine.runs_pairOutput _ _ input _ _ hPaths hDiffA)) (Machine.runs_upwardMask G T hT r (U a \ U b))
  let uA : Edges G := if a ≠ b ∧ G.upward T r (U a \ U b) then U a \ U b else U a
  let uB : Edges G := if a ≠ b ∧ ¬ G.upward T r (U a \ U b) then U b \ U a else U b
  have hNewA := Machine.runs_selectMaskQuery _ _ _ (Machine.runs_andQuery _ _ hDiffers hUp) hDiffA hOldA (by simp [setWord])
  have hNewB := Machine.runs_selectMaskQuery _ _ _
    (Machine.runs_andQuery _ _ hDiffers (Machine.runs_negateBit _ hUp)) hDiffB hOldB (by simp [setWord])
  have hNewA' : _ := hNewA
  have hNewB' : _ := hNewB
  have heA : (if (!decide (a = b) && decide (G.upward T r (U a \ U b))) then setWord (U a \ U b)
      else setWord (U a)) = setWord uA := by
    by_cases h₁ : a = b <;> by_cases h₂ : G.upward T r (U a \ U b) <;> simp [uA,h₁,h₂]
  have heB : (if (!decide (a = b) && !decide (G.upward T r (U a \ U b))) then setWord (U b \ U a)
      else setWord (U b)) = setWord uB := by
    by_cases h₁ : a = b <;> by_cases h₂ : G.upward T r (U a \ U b) <;> simp [uB,h₁,h₂]
  rw [heA] at hNewA'
  rw [heB] at hNewB'
  let U' := Function.update U a uA
  let U'' := Function.update U' b uB
  have hEditA := Machine.runs_replaceMaskAt entries a.val (setWord uA) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    simp [setWord])
  rw [show entries.length = n from List.length_ofFn] at hEditA
  have hChangeA := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hA (Machine.runs_pairOutput _ _ input _ _ hNewA' hMasks)) hEditA
  rw [table_update U a uA] at hChangeA
  let entries' := List.ofFn fun i => setWord (U' i)
  have hEditB := Machine.runs_replaceMaskAt entries' b.val (setWord uB) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    simp [setWord])
  rw [show entries'.length = n from List.length_ofFn] at hEditB
  have hChangeB := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hB (Machine.runs_pairOutput _ _ input _ _ hNewB'
      (Machine.runs_pairOutput _ _ input _ _ hCount hChangeA))) hEditB
  have hEditFinal : entries'.set b.val (setWord uB) = List.ofFn (fun i => setWord (U'' i)) := table_update U' b uB
  rw [hEditFinal] at hChangeB
  have hout := Machine.runs_pairOutput _ _ input _ _ hc (Machine.runs_pairOutput _ _ input _ _ hCount hChangeB)
  have heq : U'' = if a = b then U else G.trimCoverPair T r U (a,b) := by
    by_cases hSame : a = b
    · simp [U'',U',uA,uB,hSame]
    · by_cases hDis : Disjoint (U a) (U b)
      · have ha : U a \ U b = U a := sdiff_eq_self_of_disjoint hDis
        have hb : U b \ U a = U b := sdiff_eq_self_of_disjoint hDis.symm
        simp [U'',U',uA,uB,hSame,trimCoverPair,hDis,ha,hb]
      · by_cases hIs : G.upward T r (U a \ U b)
        · have hb : U' b = U b := Function.update_of_ne (Ne.symm hSame) ..
          have hb' : uB = U' b := by simp [uB,hIs,hb]
          change Function.update U' b uB = _
          rw [hb',Function.update_eq_self]
          funext i
          simp [U',uA,hSame,hDis,hIs,trimCoverPair,Function.update_apply]
        · funext i
          simp [U'',U',uA,uB,hSame,hDis,hIs,trimCoverPair,Function.update_apply]
  simpa only [trimPairStep,coverMemory,coverMaskTable,state,input,record,context,count,← heq] using hout

@[expose] def trimStep {G : Graph} {n : ℕ} (T : Edges G) (r : V G) (U : Fin n → Edges G)
    (p : Fin n × Fin n) : Fin n → Edges G := by
  classical
  exact if p.1 = p.2 then U else G.trimCoverPair T r U p

lemma trimStep_cover {G : Graph} {n : ℕ} (T : Edges G) (hT : G.tree T) (r : V G) (U : Fin n → Edges G)
    (hU : ∀ a, G.upward T r (U a)) (hc : T ⊆ univ.biUnion U) :
    let W := (indexPairs n).foldl (trimStep T r) U
    (∀ a, W a ⊆ U a) ∧ (∀ a, G.upward T r (W a)) ∧ T ⊆ univ.biUnion W ∧
      ∀ a b, a ≠ b → Disjoint (W a) (W b) := by
  classical
  let pairs := indexPairs n
  let good := pairs.filter fun p => p.1 ≠ p.2
  have hs (ps : List (Fin n × Fin n)) (V : Fin n → Edges G) :
      ps.foldl (trimStep T r) V = (ps.filter fun p => p.1 ≠ p.2).foldl (G.trimCoverPair T r) V := by
    induction ps generalizing V with
    | nil => rfl
    | cons p ps ih =>
      by_cases h : p.1 = p.2
      · simpa [trimStep,h] using ih V
      · simpa [trimStep,h] using ih (G.trimCoverPair T r V p)
  have hPair : ∀ p ∈ good, p.1 ∈ (univ : Finset (Fin n)) ∧ p.2 ∈ (univ : Finset (Fin n)) ∧ p.1 ≠ p.2 := by
    intro p hp
    exact ⟨mem_univ _,mem_univ _,by simpa [good] using (List.mem_filter.mp hp).2⟩
  obtain ⟨hsub,hup,hcov,hdis⟩ := trim_cover_pairs_spec G hT r good hPair U (fun a _ => hU a) hc
  change (∀ a, pairs.foldl (trimStep T r) U a ⊆ U a) ∧
    (∀ a, G.upward T r (pairs.foldl (trimStep T r) U a)) ∧ T ⊆ univ.biUnion (pairs.foldl (trimStep T r) U) ∧
    ∀ a b, a ≠ b → Disjoint (pairs.foldl (trimStep T r) U a) (pairs.foldl (trimStep T r) U b)
  rw [hs pairs U]
  refine ⟨hsub,fun a => hup a (mem_univ _),hcov,fun a b hab => hdis (a,b) ?_⟩
  have hab' : (a,b) ∈ pairs := by
    exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩
  exact List.mem_filter.mpr ⟨hab',decide_eq_true hab⟩

private lemma coverMemory_width {G : Graph} {n : ℕ} (T : Edges G) (r : V G) (U U' : Fin n → Edges G) :
    (coverMemory T r U).length = (coverMemory T r U').length := by
  have hlen (W : Fin n → Edges G) : (wordBatch (List.ofFn fun a => setWord (W a))).length = n*(2*G.m+1) := by
    simp [wordBatch,List.length_flatMap,List.map_ofFn,Function.comp_def,batch_entry_word_length,
      setWord,List.ofFn_const]
  simp only [coverMemory,coverMaskTable,frameWord_length,hlen]

private lemma trimPairTrace (G : Graph) (T : Edges G) (hT : G.tree T) (r : V G) {n : ℕ}
    (ps : List (Fin n × Fin n)) (U : Fin n → Edges G) :
    WidthPreservingWordFold trimPairStep (coverMemory T r U) (ps.map indexPairWord)
      (coverMemory T r (ps.foldl (trimStep T r) U)) := by
  induction ps generalizing U with
  | nil => exact .nil _
  | cons p ps ih =>
    exact .cons (runs_trimPairStep G T hT r U p.1 p.2)
      (coverMemory_width T r U (trimStep T r U p)) (ih (trimStep T r U p))

/-- Scan all ordered pairs of arc slots, preserving the root-path table. -/
noncomputable def Machine.trimCoverMasks : Machine :=
  let size := Machine.takeFramePayload.compose Machine.keepFrameContext
  (Machine.identityWord.pairOutput (size.compose Machine.listIndexPairs)).compose (Machine.foldWords trimPairStep)

theorem Machine.runs_trimCoverMasks (G : Graph) (T : Edges G) (hT : G.tree T) (r : V G) {n : ℕ}
    (U : Fin n → Edges G) :
    Machine.trimCoverMasks.runs (coverMemory T r U) (coverMemory T r ((indexPairs n).foldl (trimStep T r) U)) := by
  let context := coverPathContext G T r
  let masks := coverMaskTable U
  let input := coverMemory T r U
  have h₀ := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload context masks)
    (Machine.runs_keepFrameContext (List.replicate n true) (wordBatch (List.ofFn fun a => setWord (U a))))
  have hn := Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_listIndexPairs n)
  have hp := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_identityWord input) hn
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_foldWords trimPairStep _ _ _ (trimPairTrace G T hT r _ U))

end BoundedWeights
