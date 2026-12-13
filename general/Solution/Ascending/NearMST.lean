module

public import Solution.Ascending.AscendingPurchase
public import Solution.Ascending.NearMSTEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Choose the near-MST branch using the large-merger weight and preserve
the indices of any violated row. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

private def nearGridChoice : WordQuery NearGrid.packet (fun d =>
    [decide (d.raw.G.dot d.raw.d d.x.climb.x/10^20 ≤ d.raw.G.largeWeight d.raw.d d.p)]) :=
  (WordQuery.id NearGrid.packet).right.right.pipe (manyLarge.reindex NearGrid.x)

private def nearAssemblyAnswer (M : Machine) : Machine :=
  ((WordQuery.id NearGrid.packet).right.right.machine).compose M

private def emitNearAssembly (M : Machine) : Machine :=
  let localAnswer := nearAssemblyAnswer M
  let failed := (Machine.constantWord [true,true]).concatOutput (nearGridIndex.machine.concatOutput localAnswer)
  (localAnswer.compose Machine.firstBit).chooseQuery failed localAnswer

private theorem emit_assembly_good {M : Machine} (d : NearGrid) {H : Edges d.raw.G}
    (h : M.runs d.x.context (false :: setWord H)) :
    (emitNearAssembly M).runs d.packet (false :: setWord H) := by
  have hr : (nearAssemblyAnswer M).runs d.packet (false :: setWord H) :=
    Machine.runs_compose _ _ _ _ _ ((WordQuery.id NearGrid.packet).right.right.runs d) h
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit false (setWord H))
  exact Machine.runs_chooseQuery _ _ _ ht (fun h => by contradiction) (fun _ => hr)

private theorem emit_assembly_bad {M : Machine} (d : NearGrid) {H : Edges d.raw.G}
    (h : M.runs d.x.context (true :: setWord H)) :
    (emitNearAssembly M).runs d.packet (true :: true :: (guideWord d.raw.d ++ d.p.word ++ (true :: setWord H))) := by
  have hr : (nearAssemblyAnswer M).runs d.packet (true :: setWord H) :=
    Machine.runs_compose _ _ _ _ _ ((WordQuery.id NearGrid.packet).right.right.runs d) h
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit true (setWord H))
  exact Machine.runs_chooseQuery _ _ _ ht (fun _ => Machine.runs_concatOutput _ _ _ _ _
    (Machine.runs_constantWord d.packet [true,true]) (Machine.runs_concatOutput _ _ _ _ _ (nearGridIndex.runs d) hr))
    (fun h => by contradiction)

private def nearAscentAnswer (M : Machine) : Machine :=
  ((WordQuery.id NearGrid.packet).left.machine).compose M

private def emitNearAscend (M : Machine) : Machine :=
  let answer := nearAscentAnswer M
  let payload := answer.compose Machine.dropBit
  let bought := (Machine.constantWord [false]).concatOutput payload
  let row := (Machine.constantWord [false]).concatOutput (payload.compose Machine.dropBit)
  let failed := (Machine.constantWord [true,true]).concatOutput (nearGridIndex.machine.concatOutput row)
  (answer.compose Machine.firstBit).chooseQuery bought failed

private theorem emit_ascent_good {M : Machine} (d : NearGrid) {H : Edges d.raw.G}
    (h : M.runs d.x.word (true :: setWord H)) :
    (emitNearAscend M).runs d.packet (false :: setWord H) := by
  have hr : (nearAscentAnswer M).runs d.packet (true :: setWord H) :=
    Machine.runs_compose _ _ _ _ _ ((WordQuery.id NearGrid.packet).left.runs d) h
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit true (setWord H))
  have hd := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_dropBit true (setWord H))
  exact Machine.runs_chooseQuery _ _ _ ht (fun _ =>
    Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord d.packet [false]) hd) (fun h => by contradiction)

private theorem emit_ascent_bad {M : Machine} (d : NearGrid) (w : Word)
    (h : M.runs d.x.word (false :: true :: w)) :
    (emitNearAscend M).runs d.packet (true :: true :: (guideWord d.raw.d ++ d.p.word ++ (false :: w))) := by
  have hr : (nearAscentAnswer M).runs d.packet (false :: true :: w) :=
    Machine.runs_compose _ _ _ _ _ ((WordQuery.id NearGrid.packet).left.runs d) h
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit false (true :: w))
  have hd := Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ hr (Machine.runs_dropBit false (true :: w))) (Machine.runs_dropBit true w)
  have hw := Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord d.packet [false]) hd
  exact Machine.runs_chooseQuery _ _ _ ht (fun h => by contradiction)
      (fun _ => Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord d.packet [true,true])
      (Machine.runs_concatOutput _ _ _ _ _ (nearGridIndex.runs d) hw))

theorem near_mst (assembly : Machine) (ha : assembles assembly qGrid largeL) :
    ∃ M : Machine, ∀ (G : Graph) (g d : Guide G),
      let x := realPoint g
      let input := graphWord G ++ guideWord g ++ guideWord d
      2 ≤ G.n → G.normal → G.feasible univ → G.ordinary x → G.admissible d →
        (∃ w, M.runs input (true :: w) ∧ G.separatesDiamond assembly x w) ∨
        ∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.cost d H : ℝ) ≤ (2 - (gain : ℝ))*G.dot d x +
            cStar*(G.dot d x - G.mst d) := by
  obtain ⟨pick,A,hAsc⟩ := ascending_purchase
  obtain ⟨R,hRepair⟩ := connected_free_purchase
  obtain ⟨S,hAssembly⟩ := near_assembly assembly ha
  let repair := (Machine.constantWord [false]).concatOutput (connectedInput.machine.compose R)
  let packet := (Machine.identityWord.pairOutput pick).compose nearGridPacket.machine
  let purchase := nearGridChoice.machine.chooseQuery (emitNearAscend A) (emitNearAssembly S)
  let main := connectedFreeBit.machine.chooseQuery repair (packet.compose purchase)
  refine ⟨main,fun G g d hn hG hF hx hd => ?_⟩
  let x := realPoint g
  have hc : G.context x := ⟨hn,hG,hF,hx,G.positive_cost_of_normal hn hG hx.1⟩
  let raw : NearInput := ⟨G,g,d,hc,hd⟩
  have hBit := connectedFreeBit.runs raw
  by_cases hk : G.k ≤ 1
  · have hb : raw.G.k ≤ 1 := hk
    rw [decide_eq_true hb] at hBit
    obtain ⟨H,hRun,hH,hCost⟩ := hRepair G g d hc hd hk
    have hRep := Machine.runs_concatOutput _ _ raw.word _ _ (Machine.runs_constantWord raw.word [false])
      (Machine.runs_compose _ _ _ _ _ (connectedInput.runs raw) hRun)
    exact Or.inr ⟨H,Machine.runs_chooseQuery _ _ _ hBit (fun _ => hRep) (fun he => by contradiction),hH,hCost⟩
  · have hb : ¬ raw.G.k ≤ 1 := hk
    rw [decide_eq_false hb] at hBit
    obtain ⟨hPick,hBuy⟩ := hAsc G g d hc hd
    obtain ⟨p,hp,hRun,hD⟩ := hPick
    let b : NearGrid := ⟨raw,p,hp⟩
    have hPacket : packet.runs raw.word b.packet := Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord raw.word) hRun) (nearGridPacket.runs b)
    have hMany := nearGridChoice.runs b
    have hEmit (o : Word) (h : purchase.runs b.packet o) : main.runs raw.word o :=
      Machine.runs_chooseQuery _ _ _ hBit (fun he => by contradiction) (fun _ => Machine.runs_compose _ _ _ _ _ hPacket h)
    by_cases h : G.dot d x/10^20 ≤ G.largeWeight d p
    · have hMany' : b.raw.G.dot b.raw.d b.x.climb.x/10^20 ≤ b.raw.G.largeWeight b.raw.d b.p := h
      rw [decide_eq_true hMany'] at hMany
      have hEmit' (o : Word) (h : (emitNearAscend A).runs b.packet o) : main.runs raw.word o :=
        hEmit o (Machine.runs_chooseQuery _ _ _ hMany (fun _ => h) (fun he => by contradiction))
      rcases hBuy p hp with ⟨T,w,hT,hViol,hRun⟩ | ⟨H,hH,hRun,hCost⟩
      · obtain ⟨u,rfl,hOdd⟩ := G.odd_of_terminal_violation hx hT hViol
        exact Or.inl ⟨true :: (guideWord d ++ p.word ++ (false :: u)),
          hEmit' _ (emit_ascent_bad b u hRun),
          Or.inr ⟨d,p,false :: u,hd,hp,rfl,Or.inl ⟨T,u,hT,rfl,hOdd⟩⟩⟩
      · exact Or.inr ⟨H,hEmit' _ (emit_ascent_good b hRun),hH.1,
          ascent_near_bound (G.dot_nonneg (G.admissible_nonneg hd) (fun e => (hx.1.1 e).1))
            (sub_nonneg.mpr (G.dot_ge_mst hd hx)) hD
            (G.gridWeight_le hc hd hp.1) h hCost⟩
    · have hMany' : ¬ b.raw.G.dot b.raw.d b.x.climb.x/10^20 ≤ b.raw.G.largeWeight b.raw.d b.p := h
      rw [decide_eq_false hMany'] at hMany
      have hEmit' (o : Word) (h : (emitNearAssembly S).runs b.packet o) : main.runs raw.word o :=
        hEmit o (Machine.runs_chooseQuery _ _ _ hMany (fun he => by contradiction) (fun _ => h))
      have hK : 1 < G.k := Nat.lt_of_not_ge hk
      rcases hAssembly b.x hK hD (le_of_not_ge h) with ⟨H,hRun,hA,hBad⟩ | ⟨H,hRun,hH,hCost⟩
      · exact Or.inl ⟨true :: (guideWord d ++ p.word ++ (true :: setWord H)),
          hEmit' _ (emit_assembly_bad b hRun),
          Or.inr ⟨d,p,true :: setWord H,hd,hp,rfl,Or.inr ⟨hK,H,hA,rfl,hBad⟩⟩⟩
      · exact Or.inr ⟨H,hEmit' _ (emit_assembly_good b hRun),hH,hCost⟩

end WeightedECSS
