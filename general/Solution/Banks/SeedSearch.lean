module

public import Solution.Banks.SeedEncoding
import all Solution.Banks.SeedEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Enumerate four vertex positions and select the first long-cycle witness. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private abbrev Seed1 := (a : SeedData) × V a.graph
private abbrev Seed2 := (q : Seed1) × V q.1.graph
private abbrev Seed3 := (q : Seed2) × V q.1.1.graph
private abbrev Seed4 := (q : Seed3) × V q.1.1.1.graph

private def word1 (p : Seed1) : Word := frameWord (List.replicate p.2.val true) p.1.word
private def word2 (p : Seed2) : Word := frameWord (List.replicate p.2.val true) (word1 p.1)
private def word3 (p : Seed3) : Word := frameWord (List.replicate p.2.val true) (word2 p.1)
private def word4 (p : Seed4) : Word := frameWord (List.replicate p.2.val true) (word3 p.1)

private def toSeed (p : Seed4) : SeedInput := ⟨p.1.1.1.1,p.1.1.1.2,p.1.1.2,p.1.2,p.2⟩

private def candidateValid (p : SeedInput) : Prop := p.data.graph.bankSeed p.data.labels p.u p.v p.w p.z

private def candidateRow (p : SeedInput) : Word := if candidateValid p then batchEntryWord p.word else []

private def candidateQuery : WordQuery word4 (fun p => candidateRow (toSeed p)) :=
  ((seedTest.reindex toSeed).choose (WordQuery.id word4).frame (WordQuery.const word4 [])).castOutput
    (fun _ => by simp only [candidateRow,candidateValid,decide_eq_true_eq]; rfl)

private def extend3 (p : Seed3) : List SeedInput :=
  ((List.finRange p.1.1.1.graph.n).map fun z => toSeed ⟨p,z⟩).filter (fun s => decide (candidateValid s))

private def extend2 (p : Seed2) : List SeedInput :=
  (List.finRange p.1.1.graph.n).flatMap fun w => extend3 ⟨p,w⟩

private def extend1 (p : Seed1) : List SeedInput :=
  (List.finRange p.1.graph.n).flatMap fun v => extend2 ⟨p,v⟩

private def allSeeds (a : SeedData) : List SeedInput :=
  (List.finRange a.graph.n).flatMap fun u => extend1 ⟨a,u⟩

private theorem flatten_candidateRows (xs : List SeedInput) :
    (xs.map candidateRow).flatten =
      wordBatch ((xs.filter (fun s => decide (candidateValid s))).map SeedInput.word) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    by_cases h : candidateValid s <;>
      simp only [List.map_cons,List.flatten_cons,candidateRow,h,ite_false,ite_true,decide_true,decide_false,
        Bool.false_eq_true,List.filter_cons,List.nil_append,wordBatch,List.flatMap_cons] at ih ⊢ <;> rw [ih]

private theorem join_candidateRows {A : Type} (xs : List A) (f : A → List SeedInput) :
    (xs.map (fun x => wordBatch ((f x).map SeedInput.word))).flatten =
      wordBatch ((xs.flatMap f).map SeedInput.word) := by
  simp only [wordBatch,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def,List.flatten_flatten]

private def scan3 : WordQuery word3 (fun p => wordBatch ((extend3 p).map SeedInput.word)) :=
  let raw := WordQuery.id word3
  let width := raw.right.right.right.pipe (seedVertexTicks.reindex fun p : Seed3 => p.1.1.1)
  ((width.pair raw).indexed (n := fun p => p.1.1.1.graph.n) (dataWord := word3)
    (entry := fun p z => candidateRow (toSeed ⟨p,z⟩)) candidateQuery).castOutput fun p => by
      rw [List.ofFn_eq_map]
      simpa only [extend3,List.map_map,Function.comp_def] using
        flatten_candidateRows ((List.finRange p.1.1.1.graph.n).map fun z => toSeed ⟨p,z⟩)

private def scan2 : WordQuery word2 (fun p => wordBatch ((extend2 p).map SeedInput.word)) :=
  let raw := WordQuery.id word2
  let width := raw.right.right.pipe (seedVertexTicks.reindex fun p : Seed2 => p.1.1)
  ((width.pair raw).indexed (n := fun p => p.1.1.graph.n) (dataWord := word2)
    (entry := fun p w => wordBatch ((extend3 ⟨p,w⟩).map SeedInput.word)) scan3).castOutput fun p => by
      rw [List.ofFn_eq_map]
      exact join_candidateRows _ _

private def scan1 : WordQuery word1 (fun p => wordBatch ((extend1 p).map SeedInput.word)) :=
  let raw := WordQuery.id word1
  let width := raw.right.pipe (seedVertexTicks.reindex fun p : Seed1 => p.1)
  ((width.pair raw).indexed (n := fun p => p.1.graph.n) (dataWord := word1)
    (entry := fun p v => wordBatch ((extend2 ⟨p,v⟩).map SeedInput.word)) scan2).castOutput fun p => by
      rw [List.ofFn_eq_map]
      exact join_candidateRows _ _

private def scanSeeds : WordQuery SeedData.word (fun a => wordBatch ((allSeeds a).map SeedInput.word)) :=
  let raw := WordQuery.id SeedData.word
  ((seedVertexTicks.pair raw).indexed (n := fun a => a.graph.n) (dataWord := SeedData.word)
    (entry := fun a u => wordBatch ((extend1 ⟨a,u⟩).map SeedInput.word)) scan1).castOutput fun a => by
      rw [List.ofFn_eq_map]
      exact join_candidateRows _ _

private theorem seeds_mem (a : SeedData) (p : SeedInput) (hp : p ∈ allSeeds a) :
    p.data = a ∧ candidateValid p := by
  simp only [allSeeds,extend1,extend2,extend3,List.mem_flatMap,List.mem_finRange,true_and,
    List.mem_filter,decide_eq_true_eq,List.mem_map] at hp
  obtain ⟨u,v,w,⟨z,rfl⟩,hp⟩ := hp
  exact ⟨rfl,hp⟩

private theorem seeds_complete (a : SeedData) (u v w z : V a.graph)
    (h : a.graph.bankSeed a.labels u v w z) :
    ⟨a,u,v,w,z⟩ ∈ allSeeds a := by
  simp only [allSeeds,extend1,extend2,extend3,List.mem_flatMap,List.mem_finRange,true_and,
    List.mem_filter,decide_eq_true_eq,List.mem_map]
  exact ⟨u,v,w,⟨z,rfl⟩,h⟩

private def firstSeed : Machine :=
  Machine.anyBit.chooseQuery ((Machine.constantWord [true]).concatOutput Machine.keepFrameContext) (Machine.constantWord [false])

private def seedSearch : Machine := scanSeeds.machine.compose firstSeed

private theorem runs_seedSearch (a : SeedData) :
    (seedSearch.runs a.word [false] ∧ NoLongCycles (a.graph.simpleMask a.labels)) ∨
    ∃ p : SeedInput, p.data = a ∧ candidateValid p ∧ seedSearch.runs a.word (true :: p.word) := by
  cases hList : allSeeds a with
  | nil =>
    have h := scanSeeds.runs a
    rw [hList] at h
    refine Or.inl ⟨?_,?_⟩
    · exact Machine.runs_compose _ _ _ _ _ h
        (Machine.runs_chooseQuery _ _ _ (Machine.runs_anyBit []) (by simp) (fun _ => Machine.runs_constantWord [] [false]))
    · apply (no_long_cycles_iff_no_seed (a.graph.simpleMask a.labels)).mpr
      intro u v w z hs
      have hh := seeds_complete a u v w z ((a.graph.bankSeed_iff a.labels u v w z).mpr hs)
      rw [hList] at hh
      exact List.not_mem_nil hh
  | cons p ps =>
    have hp : p ∈ allSeeds a := hList.symm ▸ List.mem_cons_self
    obtain ⟨ha,hp⟩ := seeds_mem a p hp
    let tail := wordBatch (ps.map SeedInput.word)
    have hPrep := scanSeeds.runs a
    rw [hList] at hPrep
    have hWire : wordBatch ((p::ps).map SeedInput.word) = frameWord p.word tail := by
      simp only [tail,wordBatch,List.map_cons,List.flatMap_cons,frameWord,batchEntryWord,List.append_assoc,List.cons_append]
    rw [hWire] at hPrep
    have hNon : 0 < p.word.length := by simp [SeedInput.word,SeedInput.record,frameWord]
    have hAny : (frameWord p.word tail).any id = true := by
      simp [frameWord,hNon.ne']
    have hFlag := Machine.runs_anyBit (frameWord p.word tail)
    rw [hAny] at hFlag
    refine Or.inr ⟨p,ha,hp,Machine.runs_compose _ _ _ _ _ hPrep ?_⟩
    exact Machine.runs_chooseQuery _ _ _ hFlag
      (fun _ => Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord _ [true])
        (Machine.runs_keepFrameContext p.word tail)) (by simp)

end WeightedECSS.Bank
