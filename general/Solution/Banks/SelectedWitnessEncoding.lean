module

public import Solution.Banks.ChainDoubleEncoding
import all Solution.Banks.ChainDoubleEncoding
import all Solution.Banks.ChainWitnessEncoding
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.BankWeights
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.ComponentQuotient
import Solution.Machines.ComponentMasks
import Solution.Machines.Conditional
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Emit the minimum witnessing physical label for each selected center. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def witnessPickWord (a : CenterIndex) : Word :=
  frameWord (List.replicate a.2.val true) a.1.planWord

private abbrev PickedCenter := {a : CenterIndex // a.2 ∈ a.1.centerVertices}

private def pickedCenterWord (a : PickedCenter) : Word := witnessPickWord a.val

private def pickedRank (a : PickedCenter) : {s // s ∈ a.val.1.centers} :=
  ⟨a.val.1.rank a.val.2,a.val.1.centerVertices_image ▸ mem_image_of_mem _ a.property⟩

private def pickWitnessTicks : WordQuery pickedCenterWord (fun a =>
    List.replicate (a.val.1.witness (pickedRank a)).val true) :=
  let raw := WordQuery.id pickedCenterWord
  let query := (raw.left.pair raw.right.left).pipe (cachedWitnessMask.reindex (Subtype.val : PickedCenter → CenterIndex))
  query.mapOutput Machine.minimumMaskIndex (fun a =>
    Machine.runs_minimumMaskIndex _ (a.val.1.witnessMask_nonempty (a.val.1.center_subset (pickedRank a).property)))

private def pickedMask (p : CenterIndex) : Edges p.1.p.G :=
  if h : p.2 ∈ p.1.centerVertices then {p.1.witness (pickedRank ⟨p,h⟩)} else ∅

private def pickedMaskQuery : WordQuery witnessPickWord (fun p => setWord (pickedMask p)) :=
  let raw := WordQuery.id witnessPickWord
  let width := raw.right.pipe (planLabelWidth.reindex Sigma.fst)
  let w := width.reindex (Subtype.val : PickedCenter → CenterIndex)
  let single := (pickWitnessTicks.pair (w.pair (WordQuery.const pickedCenterWord []))).mapOutput
    Machine.singletonMask (fun p => Machine.runs_singletonMask (p.val.1.witness (pickedRank p)) [])
  let empty := width.mapOutput (output := fun p => setWord (∅ : Edges p.1.p.G))
    (Machine.mapWord (fun _ => [false]) []) fun p => by
      simpa [setWord,List.ofFn_const,List.flatMap_replicate] using
        Machine.runs_mapWord (fun _ => [false]) [] (List.replicate p.1.p.G.m true)
  let test := raw.left.maskBit raw.right.right
  ⟨test.machine.chooseQuery single.machine empty.machine,fun p =>
    Machine.runs_chooseQuery _ _ _ (test.runs p)
      (fun h => by
        have hp := of_decide_eq_true h
        simpa only [pickedMask,hp,dite_true,pickedCenterWord] using single.runs ⟨p,hp⟩)
      (fun h => by
        have hp := of_decide_eq_false h
        simpa only [pickedMask,hp,dite_false] using empty.runs p)⟩

private def witnessesQuery : WordQuery ChainPurchaseInput.planWord (fun c => setWord c.witnesses) :=
  let raw := WordQuery.id ChainPurchaseInput.planWord
  let n := raw.left.left.pipe chainVertexWidth
  let batch := (n.pair raw).indexedFramed (n := fun c => c.p.Q.n) (dataWord := ChainPurchaseInput.planWord)
    (entry := fun c v => setWord (pickedMask ⟨c,v⟩)) pickedMaskQuery
  (planLabelWidth.pair batch).mapOutput Machine.unionMasks fun c => by
    let masks : List (Edges c.p.G) := List.ofFn fun e : V c.p.Q => pickedMask ⟨c,e⟩
    have hu : masks.toFinset.biUnion id = c.witnesses := by
      ext f
      simp only [masks,mem_biUnion,List.mem_toFinset,List.mem_ofFn,id_eq,ChainPurchaseInput.witnesses,mem_image,mem_attach,true_and]
      constructor
      · rintro ⟨A,⟨v,rfl⟩,hf⟩
        by_cases hv : v ∈ c.centerVertices
        · exact ⟨pickedRank ⟨⟨c,v⟩,hv⟩,
            (mem_singleton.mp (by simpa only [pickedMask,hv,dite_true] using hf)).symm⟩
        · simp [pickedMask,hv] at hf
      · rintro ⟨s,rfl⟩
        have h : s.val ∈ c.centerVertices.image c.rank := c.centerVertices_image.symm ▸ s.property
        obtain ⟨v,hv,he⟩ := mem_image.mp h
        have hEq : pickedRank ⟨⟨c,v⟩,hv⟩ = s := Subtype.ext he
        exact ⟨_,⟨v,rfl⟩,by simp [pickedMask,hv,hEq]⟩
    simpa only [masks,List.map_ofFn,Function.comp_def,hu] using Machine.runs_unionMasks masks

end WeightedECSS.Bank
