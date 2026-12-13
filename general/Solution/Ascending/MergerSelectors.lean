module

public import Solution.Ascending.MergerExternal
public import Solution.Graph.ShoreMaskEncoding
import all Solution.Ascending.MergerTables
import all Solution.Graph.DenseComponentEncoding
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.ComponentEdges
import Solution.Graph.ComponentRefinement
import Solution.Machines.FamilyEncoding
import Solution.Machines.Determinism
import Mathlib.Tactic

/-! Read the parent children and the candidate terminal blocks from their canonical physical vertices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

private def mergerGraph : WordQuery WireInput.working (fun x => graphWord x.c.G) :=
  (WordQuery.id WireInput.working).left.pipe graphQuery

private def mergerGuide : WordQuery WireInput.working (fun x => guideWord x.guide) :=
  (WordQuery.id WireInput.working).left.pipe labelGuideQuery

private def mergerIndex : WordQuery WireInput.working (fun x => List.replicate x.c.i true) :=
  (WordQuery.id WireInput.working).left.pipe bandIndexQuery

private def mergerShore : WordQuery WireInput.working (fun x => setWord x.c.C) :=
  (WordQuery.id WireInput.working).left.pipe shoreQuery

private def mergerEntry : WordQuery WireInput.working (fun x => setWord x.c.A) :=
  (WordQuery.id WireInput.working).left.pipe entryQuery

private def mergerHierarchy : WordQuery WireInput.working (fun x => x.c.a.bandTable (x.c.i+2)) :=
  (WordQuery.id WireInput.working).left.pipe hierarchyQuery

private def mergerBand : WordQuery WireInput.working (fun x => x.c.a.bandRow x.c.i) :=
  mergerHierarchy.bandRowAt (G := fun x : WireInput => x.c.G) (a := fun x => x.c.a) (count := fun x => x.c.i+2) (j := fun x => x.c.i) (fun x => by omega) mergerIndex

private def mergerNextBand : WordQuery WireInput.working (fun x => x.c.a.bandRow (x.c.i+1)) :=
  mergerHierarchy.bandRowAt (G := fun x : WireInput => x.c.G) (a := fun x => x.c.a) (count := fun x => x.c.i+2) (j := fun x => x.c.i+1) (fun x => by omega) mergerIndex.nextTicks

private def mergerExternal : WordQuery WireInput.working (fun x => setWord x.c.X) :=
  let current := mergerHierarchy.bandNowAt (G := fun x : WireInput => x.c.G) (a := fun x => x.c.a) (count := fun x => x.c.i+2) (j := fun x => x.c.i) (fun x => by omega) mergerIndex
  (mergerGraph.pair (mergerShore.pair (current.pair mergerBand))).mapOutput Machine.externalMask
    (fun x => Machine.runs_externalMask x.c.a x.c.i x.c.C x.c.ready.1 x.c.large.1)

private abbrev MergerVertex := (x : WireInput) × V x.c.G

private def mergerVertexWord (v : MergerVertex) : Word := frameWord (List.replicate v.2.val true) v.1.working

private def childAt (c : Merger) (v : V c.G) : Shore c.G := c.a.partAt c.i v

private def blockAt (c : Merger) (v : V c.G) : Shore c.G := c.G.component c.inside v

private theorem childAt_mem (c : Merger) (v : V c.G) : c.childAt v ∈ c.a.parts c.i :=
  (c.G.mem_components_iff _ _).mpr ⟨v,rfl⟩

private theorem blockAt_mem (c : Merger) (v : V c.G) : c.blockAt v ∈ c.G.components c.inside :=
  (c.G.mem_components_iff _ _).mpr ⟨v,rfl⟩

private theorem blockAt_subset_child (c : Merger) (v : V c.G) : c.blockAt v ⊆ c.childAt v := by
  have h : c.childAt v ∈ c.G.components c.A := c.pre.2.2.symm ▸ c.childAt_mem v
  exact c.G.component_subset_of_mem sdiff_subset h ((c.G.mem_component_iff _ _ _).mpr (c.G.joined_refl _ _))

private def childMask : WordQuery mergerVertexWord (fun v => setWord (v.1.c.childAt v.2)) :=
  let raw := WordQuery.id mergerVertexWord
  (raw.right.pipe (mergerBand.reindex fun v : MergerVertex => v.1)).bandPartAt (v := fun v : MergerVertex => v.2) raw.left

private def blockMask : WordQuery mergerVertexWord (fun v => setWord (v.1.c.blockAt v.2)) :=
  let raw := WordQuery.id mergerVertexWord
  raw.left.batchLookup (i := fun v : MergerVertex => v.2) (record := fun (v : MergerVertex) u => setWord (v.1.c.blockAt u))
    raw.right.right.right.right.right.right.left

private def childWithin : WordQuery mergerVertexWord (fun v => [decide (v.1.c.childAt v.2 ⊆ v.1.c.C)]) :=
  childMask.subsetBit ((WordQuery.id mergerVertexWord).right.pipe (mergerShore.reindex fun v : MergerVertex => v.1))

private def childEligible : WordQuery mergerVertexWord (fun v => [decide (v.1.c.a.eligibleChild v.1.c.i (v.1.c.childAt v.2))]) :=
  let raw := WordQuery.id mergerVertexWord
  let rest := (raw.right.pipe (mergerBand.reindex fun v : MergerVertex => v.1)).left
  let later := (raw.right.pipe (mergerNextBand.reindex fun v : MergerVertex => v.1)).left
  let data := (raw.right.pipe (mergerGraph.reindex fun v : MergerVertex => v.1)).pair ((raw.right.pipe (mergerGuide.reindex fun v : MergerVertex => v.1)).pair (childMask.pair (rest.pair later)))
  data.mapOutput Machine.childEligible (fun v => Machine.runs_childEligible v.1.c.a v.1.guide v.1.realGuide v.1.c.i (v.1.c.childAt v.2))

private def childRoot : WordQuery mergerVertexWord (fun v => [decide
    (v.1.c.G.componentRoot (univ \ v.1.c.a.rest v.1.c.i) v.2 = v.2)]) :=
  let idx : WordQuery mergerVertexWord (fun v => List.replicate (v.1.c.G.componentRoot (univ \ v.1.c.a.rest v.1.c.i) v.2).val true) :=
    childMask.mapOutput Machine.minimumMaskIndex (fun v => Machine.runs_minimumMaskIndex _
      (v.1.c.G.component_nonempty_at (univ \ v.1.c.a.rest v.1.c.i) v.2))
  (idx.natValue.eqNat (WordQuery.id mergerVertexWord).left.natValue).castOutput fun v => by simp only [Fin.val_inj]

private def childRepresentative (c : Merger) (v : V c.G) : Prop :=
  c.G.componentRoot (univ \ c.a.rest c.i) v = v ∧ c.childAt v ⊆ c.C

private theorem childRepresentative_spec (c : Merger) (S : Shore c.G) : S ∈ c.kids ↔
    ∃ v, childRepresentative c v ∧ c.childAt v = S := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (c.G.mem_components_iff _ S).mp ((mem_filter.mp h).1 : S ∈ c.G.components (univ \ c.a.rest c.i))
    let v := c.G.componentRoot (univ \ c.a.rest c.i) u
    have hv := c.G.componentRoot_mem (univ \ c.a.rest c.i) u
    have he := c.G.component_eq_of_mem (c.childAt_mem u) hv
    change c.childAt v = c.childAt u at he
    refine ⟨v,⟨?_,(he.trans hu).symm ▸ (mem_filter.mp h).2⟩,he.trans hu⟩
    exact (c.G.componentRoot_eq_iff _ _ _).mpr (c.G.joined_symm ((c.G.mem_component_iff _ _ _).mp hv))
  · rintro ⟨v,⟨_,hv⟩,rfl⟩
    exact mem_filter.mpr ⟨c.childAt_mem v,hv⟩

private theorem childRepresentative_inj (c : Merger) : Set.InjOn c.childAt {v | childRepresentative c v} := by
  intro u hu v hv h
  have hRoots := (c.G.componentRoot_eq_iff (univ \ c.a.rest c.i) u v).mpr
    ((c.G.component_eq_iff (univ \ c.a.rest c.i) u v).mp h)
  exact hu.1.symm.trans (hRoots.trans hv.1)

private def blockRoot : WordQuery mergerVertexWord (fun v => [decide (v.2 ∈ v.1.c.G.componentRoots v.1.c.inside)]) :=
  let roots := (WordQuery.id mergerVertexWord).right.right.right.right.right.right.right
  (WordQuery.id mergerVertexWord).left.maskBit (i := fun v : MergerVertex => v.2) roots

private def candidateBlock (c : Merger) (v : V c.G) : Prop :=
  childRepresentative c (c.G.componentRoot (univ \ c.a.rest c.i) v) ∧ c.a.eligibleChild c.i (c.childAt v) ∧
    (c.G.cut c.A (c.blockAt v)).card ≤ 1

private theorem childAt_root (c : Merger) (v : V c.G) :
    c.childAt (c.G.componentRoot (univ \ c.a.rest c.i) v) = c.childAt v :=
  c.G.component_eq_of_mem (c.childAt_mem v) (c.G.componentRoot_mem _ _)

private theorem child_root_fixed (c : Merger) (v : V c.G) :
    c.G.componentRoot (univ \ c.a.rest c.i) (c.G.componentRoot (univ \ c.a.rest c.i) v) = c.G.componentRoot (univ \ c.a.rest c.i) v :=
  (c.G.componentRoot_eq_iff _ _ _).mpr (c.G.joined_symm ((c.G.mem_component_iff _ _ _).mp (c.G.componentRoot_mem _ _)))

private theorem candidateBlock_iff (c : Merger) (v : V c.G) :
    candidateBlock c v ↔ c.blockAt v ∈ c.a.candidateBlocks c.i c.A c.C := by
  simp only [candidateBlock,childRepresentative,child_root_fixed,childAt_root,true_and]
  constructor
  · rintro ⟨hC,hE,hD⟩
    exact mem_biUnion.mpr ⟨c.childAt v,mem_filter.mpr ⟨mem_filter.mpr ⟨c.childAt_mem v,hC⟩,hE⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨c.blockAt_mem v,c.blockAt_subset_child v⟩,hD⟩⟩
  · intro h
    obtain ⟨D,hD,hB⟩ := mem_biUnion.mp h
    have hv : v ∈ c.blockAt v := (c.G.mem_component_iff _ _ _).mpr (c.G.joined_refl _ _)
    have hD' : D ∈ c.a.parts c.i := (mem_filter.mp (mem_filter.mp hD).1).1
    have he : c.childAt v = D := c.G.component_eq_of_mem hD' ((mem_filter.mp (mem_filter.mp hB).1).2 hv)
    exact ⟨he.symm ▸ (mem_filter.mp (mem_filter.mp hD).1).2,he.symm ▸ (mem_filter.mp hD).2,(mem_filter.mp hB).2⟩

private def candidateBit : WordQuery mergerVertexWord (fun v => [decide (candidateBlock v.1.c v.2)]) :=
  let raw := WordQuery.id mergerVertexWord
  let graph := raw.right.pipe (mergerGraph.reindex fun v : MergerVertex => v.1)
  let bought := raw.right.pipe (mergerEntry.reindex fun v : MergerVertex => v.1)
  let cnt := (graph.cutMask (G := fun v : MergerVertex => v.1.c.G) bought blockMask).maskCard
  let small := cnt.compareNat (WordQuery.const mergerVertexWord (natWord 2))
  ((childWithin.andBit childEligible).andBit small).castOutput fun v => by
    simp only [← Bool.decide_and,candidateBlock,childRepresentative,child_root_fixed,childAt_root,true_and,Nat.lt_succ_iff,and_assoc]

private theorem blockRepresentative_spec (c : Merger) (S : Shore c.G) : S ∈ c.a.candidateBlocks c.i c.A c.C ↔
    ∃ v, (v ∈ c.G.componentRoots c.inside ∧ candidateBlock c v) ∧ c.blockAt v = S := by
  constructor
  · intro h
    have hb : S ∈ c.G.components c.inside := by
      obtain ⟨D,_,hD⟩ := mem_biUnion.mp h
      exact (mem_filter.mp (mem_filter.mp hD).1).1
    obtain ⟨u,hu⟩ := (c.G.mem_components_iff _ _).mp hb
    let v := c.G.componentRoot c.inside u
    have he : c.blockAt v = S := c.G.component_eq_of_mem hb (hu ▸ c.G.componentRoot_mem c.inside u)
    exact ⟨v,⟨c.G.componentRoot_mem_roots c.inside u,(candidateBlock_iff c v).mpr (he.symm ▸ h)⟩,he⟩
  · rintro ⟨v,⟨_,hv⟩,rfl⟩
    exact (candidateBlock_iff c v).mp hv

private theorem blockRepresentative_inj (c : Merger) : Set.InjOn c.blockAt
    {v | v ∈ c.G.componentRoots c.inside ∧ candidateBlock c v} := by
  intro u hu v hv he
  have hRoots := (c.G.componentRoot_eq_iff c.inside u v).mpr ((c.G.component_eq_iff c.inside u v).mp he)
  change u ∈ c.G.componentRoots c.inside ∧ _ at hu
  change v ∈ c.G.componentRoots c.inside ∧ _ at hv
  rwa [(componentRoot_fixed_iff _ _ _).mpr hu.1,(componentRoot_fixed_iff _ _ _).mpr hv.1] at hRoots

private def mergerBlocks : WordQuery WireInput.working (fun x => familyWord (x.c.a.candidateBlocks x.c.i x.c.A x.c.C)) :=
  let raw := WordQuery.id WireInput.working
  let width := mergerGraph.vertexTicks (G := fun x : WireInput => x.c.G)
  let one : WordQuery mergerVertexWord (fun v => @ite Word (v.2 ∈ v.1.c.G.componentRoots v.1.c.inside ∧ candidateBlock v.1.c v.2)
      (Classical.propDecidable _) (batchEntryWord (setWord (v.1.c.blockAt v.2))) []) :=
    ((blockRoot.andBit candidateBit).choose blockMask.frame (WordQuery.const mergerVertexWord [])).castOutput
      (fun v => by
        by_cases h : v.2 ∈ v.1.c.G.componentRoots v.1.c.inside ∧ candidateBlock v.1.c v.2 <;> simp [← Bool.decide_and,h])
  (width.pair raw).representedFamily (dataWord := WireInput.working) (p := fun x (v : V x.c.G) => v ∈ x.c.G.componentRoots x.c.inside ∧ candidateBlock x.c v)
    (s := fun x v => x.c.blockAt v) width one (fun x => blockRepresentative_spec x.c) (fun x => blockRepresentative_inj x.c)

private def mergerSites : WordQuery WireInput.working (fun x => setWord ((x.c.a.candidateBlocks x.c.i x.c.A x.c.C).biUnion id)) :=
  let width := mergerGraph.vertexTicks (G := fun x : WireInput => x.c.G)
  let masks := (width.pair mergerBlocks).mapOutput Machine.frameFamily (fun x => Machine.runs_frameMaskFamily x.c.n_pos _)
  (width.pair masks).mapOutput Machine.unionMasks fun x => by
    let B := x.c.a.candidateBlocks x.c.i x.c.A x.c.C
    have hY : ∀ w ∈ familyMasks B, ∃ S : Shore x.c.G, setWord S = w := by
      intro w hw
      obtain ⟨S,_,rfl⟩ := (mem_familyMasks B w).mp hw
      exact ⟨S,rfl⟩
    let sorted := (familyMasks B).attach.map (fun v => (hY v.val v.property).choose)
    have hMap : sorted.map setWord = familyMasks B := by
      simp only [sorted,List.map_map,Function.comp_def]
      have h := List.map_congr_left (l := (familyMasks B).attach) (f := fun v => setWord (hY v.val v.property).choose)
        (g := Subtype.val) (fun v _ => (hY v.val v.property).choose_spec)
      rw [h]
      exact List.attach_map_subtype_val _
    have hF : sorted.toFinset = B := by
      ext S
      rw [List.mem_toFinset]
      constructor
      · intro h
        have hs : setWord S ∈ sorted.map setWord := List.mem_map.mpr ⟨S,h,rfl⟩
        rw [hMap] at hs
        obtain ⟨D,hD,he⟩ := (mem_familyMasks B _).mp hs
        exact setWord_injective he ▸ hD
      · intro h
        have hs := (mem_familyMasks B (setWord S)).mpr ⟨S,h,rfl⟩
        rw [← hMap] at hs
        obtain ⟨D,hD,he⟩ := List.mem_map.mp hs
        exact setWord_injective he ▸ hD
    simpa only [hMap,hF] using Machine.runs_unionMasks sorted

private def mergerCandidates : WordQuery WireInput.working (fun x => setWord (x.c.a.candidates x.c.i x.c.A x.c.C)) :=
  mergerGraph.internalMask (G := fun x : WireInput => x.c.G) mergerExternal mergerSites

end WeightedECSS.Graph.Climb.Merger
