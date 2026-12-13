module

public import Solution.Banks.PairEncoding
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.MaskMinimum
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Obtain the full complementary-label mask and a fixed option for every bank. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def Data.options (a : Data) : Edges a.input.G :=
  univ.filter fun e => ∃ f, pairFilter a e f

private theorem Data.options_mem {a : Data} {e : E a.input.G} :
    e ∈ a.options ↔ e ∈ a.input.X ∧ ∃ f ∈ a.input.X, a.input.G.oppositeChoices a.input.F e f := by
  constructor
  · intro h
    obtain ⟨f,he,hf,hp⟩ := (mem_filter.mp h).2
    exact ⟨he,f,hf,hp⟩
  · rintro ⟨he,f,hf,hp⟩
    exact mem_filter.mpr ⟨mem_univ _,f,he,hf,hp⟩

private def dataLabelTicks : WordQuery Data.word (fun a => List.replicate a.input.G.m true) :=
  (WordQuery.id Data.word).left.pipe (labels.reindex Data.input)

private def hasOpposite : WordQuery edgeWord (fun a => [decide (a.2 ∈ a.1.options)]) :=
  let raw := WordQuery.id edgeWord
  let m := raw.right.pipe (dataLabelTicks.reindex Sigma.fst)
  ((m.pair raw).checkExists (n := fun b => b.1.input.G.m) (dataWord := edgeWord)
    (p := fun b (f : E b.1.input.G) => pairFilter b.1 b.2 f) pairFilterQuery).castOutput fun a => by
      congr 1
      exact decide_eq_decide.mpr (by simp [Data.options])

private def optionMask : WordQuery Data.word (fun a => setWord a.options) :=
  let raw := WordQuery.id Data.word
  ((dataLabelTicks.pair raw).writeMask (n := fun a => a.input.G.m) (dataWord := Data.word)
    (p := fun a (e : E a.input.G) => e ∈ a.options) hasOpposite).castOutput fun a => by
      congr 1
      ext e
      simp

private def Data.labelWord (a : Data) : Word := frameWord a.word (setWord a.options)

private def prepareLabelData : WordQuery Data.word Data.labelWord :=
  (WordQuery.id Data.word).pair optionMask

private abbrev LabelIndex := (a : Data) × E a.input.G
private def labelIndexWord (a : LabelIndex) : Word := frameWord (List.replicate a.2.val true) a.1.labelWord
private def labelEdge (a : LabelIndex) : EdgeIndex := a

private def labelEdgeQuery : WordQuery labelIndexWord (fun b => edgeWord (labelEdge b)) :=
  let raw := WordQuery.id labelIndexWord
  raw.left.pair raw.right.left

private def labelEligible : WordQuery labelIndexWord (fun e =>
    [decide (e.2 ∈ e.1.input.G.internal e.1.input.X (e.1.input.U.biUnion id))]) :=
  labelEdgeQuery.pipe (insideEligible.reindex labelEdge)

private abbrev LabelPair := (e : LabelIndex) × E e.1.input.G
private def labelPairWord (a : LabelPair) : Word := frameWord (List.replicate a.2.val true) (labelIndexWord a.1)
private def labelPair (a : LabelPair) : PairIndex := ⟨a.1,a.2⟩

private def labelPairQuery : WordQuery labelPairWord (fun b => pairWord (labelPair b)) :=
  let raw := WordQuery.id labelPairWord
  raw.left.pair (raw.right.pipe (labelEdgeQuery.reindex Sigma.fst))

private def hasBankWitness (a : LabelPair) : Prop :=
  a.1.2 ∈ a.1.1.input.X ∧ a.2 ∈ a.1.1.options ∧ a.1.1.input.G.sameLocalBank a.1.1.input.F a.1.2 a.2

private def bothBankCandidates : WordQuery labelPairWord
    (fun a => [decide (a.1.2 ∈ a.1.1.input.X ∧ a.2 ∈ a.1.1.options)]) :=
  let raw := WordQuery.id labelPairWord
  let e := raw.right.pipe (labelEdgeQuery.reindex Sigma.fst)
  ((e.pipe (inCandidates.reindex fun a : LabelPair => labelEdge a.1)).andBit
    (raw.left.maskBit raw.right.right.right)).castOutput fun _ => by congr 1

private abbrev BankCandidates := {a : LabelPair // a.1.2 ∈ a.1.1.input.X ∧ a.2 ∈ a.1.1.options}

private def bankWitnessQuery : WordQuery labelPairWord (fun a => [decide (hasBankWitness a)]) :=
  let eq := (labelPairQuery.reindex (Subtype.val : BankCandidates → LabelPair)).pipe
    (sameBankQuery.reindex (fun a : BankCandidates =>
    ⟨labelPair a.val,a.property.1,(Data.options_mem.mp a.property.2).1⟩))
  ⟨bothBankCandidates.machine.chooseQuery eq.machine (Machine.constantWord [false]),fun a =>
    Machine.runs_chooseQuery _ _ _ (bothBankCandidates.runs a)
      (fun h => by
        have hp : a.1.2 ∈ a.1.1.input.X ∧ a.2 ∈ a.1.1.options := of_decide_eq_true h
        have hr := eq.runs ⟨a,hp⟩
        simpa only [hasBankWitness,hp.1,hp.2,true_and,labelPair,labelPairWord,Function.comp_def] using hr)
      (fun h => by
        have hn : ¬ hasBankWitness a := fun hp => of_decide_eq_false h ⟨hp.1,hp.2.1⟩
        rw [decide_eq_false hn]
        exact Machine.runs_constantWord _ [false])⟩

private def labelIndexTicks : WordQuery labelIndexWord (fun a => List.replicate a.1.input.G.m true) :=
  (WordQuery.id labelIndexWord).right.left.pipe (dataLabelTicks.reindex Sigma.fst)

private def Data.complementary (a : Data) : Edges a.input.G :=
  a.input.G.complementaryLabels a.input.F a.input.X a.input.U

private theorem complementary_iff (a : LabelIndex) :
    a.2 ∈ a.1.complementary ↔
      a.2 ∈ a.1.input.G.internal a.1.input.X (a.1.input.U.biUnion id) ∧ ∃ f, hasBankWitness ⟨a,f⟩ := by
  simp only [Data.complementary,Graph.complementaryLabels,mem_filter,hasBankWitness,Data.options_mem]
  constructor
  · rintro ⟨he,f,hf,g,hg,hbank,hopp⟩
    exact ⟨he,f,(mem_filter.mp he).1,⟨hf,g,hg,hopp⟩,hbank⟩
  · rintro ⟨he,f,_,⟨hf,g,hg,hopp⟩,hbank⟩
    exact ⟨he,f,hf,g,hg,hbank,hopp⟩

private def complementaryBit : WordQuery labelIndexWord (fun a => [decide (a.2 ∈ a.1.complementary)]) :=
  let raw := WordQuery.id labelIndexWord
  let witness := (labelIndexTicks.pair raw).checkExists (n := fun a => a.1.input.G.m) (dataWord := labelIndexWord)
    (p := fun a (f : E a.1.input.G) => hasBankWitness ⟨a,f⟩) bankWitnessQuery
  (labelEligible.andBit witness).castOutput fun a => by
    congr 1
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr (complementary_iff a).symm

private def complementaryMask : WordQuery Data.labelWord (fun a => setWord a.complementary) :=
  let raw := WordQuery.id Data.labelWord
  let m := raw.left.pipe dataLabelTicks
  ((m.pair raw).writeMask (n := fun a => a.input.G.m) (dataWord := Data.labelWord)
    (p := fun a (e : E a.input.G) => e ∈ a.complementary) complementaryBit).castOutput fun a => by
      congr 1
      ext e
      simp

end WeightedECSS.Bank
