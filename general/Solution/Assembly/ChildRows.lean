module

public import Solution.Assembly.Hierarchy
public import Solution.Frontier.FrontierInput
public import Solution.Frontier.CanonicalMasks
public import Solution.Machines.FamilyEncoding
import Solution.Machines.UnaryArithmetic
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.RecordProducts
import Solution.Terminal.Records
import Mathlib.Tactic

/-! Read the immediate children from the hierarchy table by testing
proper containment and excluding a cluster strictly in between. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

namespace WordQuery

def strictMask {T : Type} {word : T → Word} {n : T → ℕ} {S R : (x : T) → Finset (Fin (n x))}
    (s : WeightedECSS.WordQuery word (fun x => setWord (S x)))
    (r : WeightedECSS.WordQuery word (fun x => setWord (R x))) :
    WeightedECSS.WordQuery word (fun x => [decide (S x ⊂ R x)]) :=
  ((s.subsetBit r).andBit (s.equalMaskBit r).notBit).castOutput fun x => by
    have hh (P Q : Prop) [hp : Decidable P] [hq : Decidable Q] [hr : Decidable (P ∧ ¬ Q)] :
        (@decide P hp && !(@decide Q hq)) = @decide (P ∧ ¬ Q) hr := by
      by_cases h : P <;> by_cases h' : Q <;> simp [h,h']
    simp only [Finset.ssubset_iff_subset_ne]
    exact congrArg (fun b => [b]) (hh _ _)

end WordQuery

namespace ChildRows

variable (a : FrontierInput)

@[reducible, expose] def rows : List (Shore a.G) := a.G.hierarchyRows a.d

private def hierarchyArgs : WordQuery FrontierInput.parsed (fun a =>
    (⟨a.G,a.d,a.hD⟩ : HierarchyInput).word) :=
  let raw := WordQuery.id FrontierInput.parsed
  (raw.left.pair raw.right.left).castOutput fun a => by
    simp only [HierarchyInput.word,guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

def hierarchyBatch : WordQuery FrontierInput.parsed (fun a => wordBatch ((rows a).map setWord)) :=
  hierarchyArgs.pipe (HierarchyInput.enumerate.reindex (fun a : FrontierInput => ⟨a.G,a.d,a.hD⟩))

def hierarchyCount : WordQuery FrontierInput.parsed (fun a => List.replicate (rows a).length true) :=
  let raw := WordQuery.id FrontierInput.parsed
  let n := raw.left.vertexTicks (G := fun a : FrontierInput => a.G)
  let m := (raw.left.edgeTicks (G := fun a : FrontierInput => a.G)).nextTicks
  let times := (m.pair n).mapOutput Machine.repeatWord (fun a => Machine.runs_multiplyUnary (a.G.m+1) a.G.n)
  (n.append times).castOutput fun a => by rw [List.replicate_append_replicate,a.G.hierarchyRows_length]

@[reducible, expose] def context : Word :=
  frameWord (List.replicate (rows a).length true)
    (frameWord (setWord a.C) (wordBatch ((rows a).map setWord)))

def contextQuery : WordQuery FrontierInput.parsed context :=
  hierarchyCount.pair ((WordQuery.id FrontierInput.parsed).right.right.right.left.pair hierarchyBatch)

abbrev Job := (a : FrontierInput) × Fin (rows a).length

@[reducible] def job (r : Job) : Word :=
  frameWord (List.replicate r.2.val true) (context r.1)

def readRow : WordQuery job (fun r => setWord ((rows r.1).get r.2)) :=
  let raw := WordQuery.id job
  let tab : WordQuery job (fun r => wordBatch (List.ofFn fun i : Fin (rows r.1).length =>
      setWord ((rows r.1).get i))) := raw.right.right.right.castOutput fun r => by
        rw [← List.ofFn_getElem_eq_map]
        rfl
  raw.left.batchLookup (i := fun r : Job => r.2) tab

private abbrev Compare := (r : Job) × Fin (rows r.1).length

@[reducible] private def compareWord (x : Compare) : Word :=
  frameWord (List.replicate x.2.val true) (job x.1)

private def notBetween : WordQuery compareWord (fun x => [decide (¬ ((rows x.1.1).get x.1.2 ⊂ (rows x.1.1).get x.2 ∧
    (rows x.1.1).get x.2 ⊂ x.1.1.C))]) :=
  let raw := WordQuery.id compareWord
  let F := raw.right.pipe (readRow.reindex (fun x : Compare => x.1))
  let D := (raw.left.pair raw.right.right).pipe (readRow.reindex (fun x : Compare => ⟨x.1.1,x.2⟩))
  let C : WordQuery compareWord (fun x => setWord x.1.1.C) := raw.right.right.right.left
  ((WordQuery.strictMask F D).andBit (WordQuery.strictMask D C)).notBit.castOutput fun x => by
    simp only [← Bool.decide_and,← decide_not]

@[expose] def selected (i : Fin (rows a).length) : Bool :=
  decide ((rows a).get i ⊂ a.C) && decide (∀ j : Fin (rows a).length,
    ¬ ((rows a).get i ⊂ (rows a).get j ∧ (rows a).get j ⊂ a.C))

private def selectedBit : WordQuery job (fun x => [selected x.1 x.2]) :=
  let raw := WordQuery.id job
  let c : WordQuery job (fun x => setWord x.1.C) := raw.right.right.left
  let below := WordQuery.strictMask readRow c
  let between := (raw.right.left.pair raw).checkAll (dataWord := job)
    (p := fun x j => ¬ ((rows x.1).get x.2 ⊂ (rows x.1).get j ∧ (rows x.1).get j ⊂ x.1.C)) notBetween
  below.andBit between

@[reducible, expose] def catalogue : MaskCatalogue where
  width := a.G.n
  size := (rows a).length
  rows i := (rows a).get i
  selected := selected a

lemma selected_iff (i : Fin (rows a).length) :
    selected a i = true ↔ (rows a).get i ∈ a.G.children a.d a.C := by
  have hc := (a.G.mem_hierarchyRows a.d _).mp (List.get_mem (rows a) i)
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨hS,hN⟩ := Bool.and_eq_true_iff.mp hm
    refine mem_filter.mpr ⟨hc,of_decide_eq_true hS,?_⟩
    rintro ⟨F,hF,h1,h2⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((a.G.mem_hierarchyRows a.d _).mpr hF)
    exact (of_decide_eq_true hN : ∀ j : Fin (rows a).length,
      ¬ ((rows a).get i ⊂ (rows a).get j ∧ (rows a).get j ⊂ a.C)) j
      ⟨hj.symm ▸ h1,hj.symm ▸ h2⟩
  · intro hm
    obtain ⟨_,hS,hN⟩ := mem_filter.mp hm
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hS,decide_eq_true (fun j ⟨h1,h2⟩ =>
      hN ⟨_,(a.G.mem_hierarchyRows a.d _).mp (List.get_mem (rows a) j),h1,h2⟩)⟩

lemma catalogue_family : (catalogue a).family = a.G.children a.d a.C := by
  ext F
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    have hh : (rows a).get i ∈ a.G.children a.d a.C := (selected_iff a i).mp (mem_filter.mp hi).2
    exact he ▸ hh
  · intro hm
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((a.G.mem_hierarchyRows a.d _).mpr (mem_filter.mp hm).1)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(selected_iff a i).mpr (hi.symm ▸ hm)⟩,hi⟩

def familyQuery : WordQuery FrontierInput.parsed (fun a => familyWord (a.G.children a.d a.C)) :=
  let raw := WordQuery.id context
  let width := raw.right.left.maskWidth
  let bits : WordQuery context (fun a => setWord (catalogue a).selectedSet) :=
    ((raw.left.pair raw).indexed (dataWord := context) (entry := fun a i => [selected a i]) selectedBit).castOutput
      (fun a => by
        rw [flatten_ofFn_singleton]
        congr 1
        funext i
        by_cases h : selected a i = true <;> simp [MaskCatalogue.selectedSet,h])
  let rowsQ : WordQuery context (fun a => (catalogue a).rowsWord) :=
    raw.right.right.castOutput fun a => by rw [← List.ofFn_getElem_eq_map]; rfl
  let answer := (raw.left.pair (width.pair (bits.pair rowsQ))).pipe (MaskCatalogue.encodeFamily.reindex catalogue)
  contextQuery.pipe (answer.castOutput (fun a => congrArg familyWord (catalogue_family a)))

def batchQuery : WordQuery FrontierInput.parsed (fun a => wordBatch (familyMasks (a.G.children a.d a.C))) :=
  let width := (WordQuery.id FrontierInput.parsed).left.vertexTicks (G := fun a : FrontierInput => a.G)
  (width.pair familyQuery).mapOutput Machine.frameFamily (fun a => Machine.runs_frameMaskFamily a.hN _)

end ChildRows
end WeightedECSS.Assembly
