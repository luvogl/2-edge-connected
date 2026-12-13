module

public import Solution.Assembly.PurchaseChoice
public import Solution.Assembly.CycleEncoding
public import Solution.Assembly.StateCheckQuery
public import Solution.Assembly.SmallMasks
public import Solution.Frontier.JoinFrontier
import Solution.Machines.RecordProducts
import Solution.Machines.BinaryFields
import Solution.Machines.Conditional
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Determinism
import Mathlib.Tactic

/-! Compare the bounded cycle enumeration with the unrestricted
frontier search and return their cheapest available purchase. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

namespace CycleTrial

variable (x : CycleTrial)

@[reducible, expose] def checked : StateCheck := ⟨x.a,x.purchase⟩
@[expose] def offer : Offer x.G := ⟨decide x.checked.good,x.purchase⟩

def offerQuery : WordQuery CycleTrial.input (fun x => x.offer.word) :=
  let raw := WordQuery.id CycleTrial.input
  let fields := raw.right.pair CycleTrial.purchaseQuery
  let valid := fields.pipe (StateCheck.stateTest.reindex CycleTrial.checked)
  valid.pair CycleTrial.purchaseQuery

end CycleTrial

namespace LocalAssembly

variable (a : FrontierInput) (L : ℕ)

@[expose] def trials : List (Offer a.G) :=
  (smallMasks a.G.m L).map fun B => (⟨a,B⟩ : CycleTrial).offer

@[expose] def bounded : Offer a.G := Offer.fold a.d Offer.unavailable (trials a L)

lemma bounded_valid (h : (bounded a L).valid = true) :
    a.G.statePurchase a.C a.X (bounded a L).bought := by
  rcases Offer.fold_origin a.d (trials a L) Offer.unavailable with hh | hh
  · have he : (bounded a L).valid = false := congrArg Offer.valid hh
    exact (Bool.noConfusion (he.symm.trans h))
  · obtain ⟨B,_,he⟩ := List.mem_map.mp hh
    have hh : (bounded a L) = (⟨a,B⟩ : CycleTrial).offer := he.symm
    rw [hh] at h ⊢
    exact of_decide_eq_true h

lemma bounded_comparison (B : Edges a.G) (hB : B.card ≤ L)
    (h : a.G.statePurchase a.C a.X (⟨a,B⟩ : CycleTrial).purchase) :
    (bounded a L).valid = true ∧ a.G.cost a.d (bounded a L).bought ≤
      a.G.cost a.d (⟨a,B⟩ : CycleTrial).purchase :=
  Offer.fold_dominates a.d Offer.unavailable (List.mem_map.mpr ⟨B,mem_smallMasks.mpr hB,rfl⟩) (decide_eq_true h)

private def trialRows : WordQuery FrontierInput.parsed (fun a => wordBatch ((trials a L).map Offer.word)) :=
  let raw := WordQuery.id FrontierInput.parsed
  let m := raw.left.edgeTicks (G := fun a : FrontierInput => a.G)
  let masks := m.pipe ((enumerateSmallMasks L).reindex (fun a : FrontierInput => a.G.m))
  (raw.pair masks).mapOutput (Machine.mapSharedRecords CycleTrial.offerQuery.frame.machine) fun a => by
    have h := Machine.runs_mapSharedRecords CycleTrial.offerQuery.frame.machine a.parsed
      (smallMasks a.G.m L) setWord (fun B => batchEntryWord (⟨a,B⟩ : CycleTrial).offer.word)
      (fun B _ => CycleTrial.offerQuery.frame.runs ⟨a,B⟩)
    simpa only [trials,wordBatch,List.map_map,List.flatMap_map,Function.comp_def] using h

private def boundedQuery : WordQuery FrontierInput.parsed (fun a => (bounded a L).word) :=
  let raw := WordQuery.id FrontierInput.parsed
  let X : WordQuery FrontierInput.parsed (fun a => setWord a.X) := raw.right.right.right.right.left
  let empty : WordQuery FrontierInput.parsed (fun a => setWord (∅ : Edges a.G)) :=
    (X.diffMask X).castOutput fun a => by rw [sdiff_self,bot_eq_empty]
  let init : WordQuery FrontierInput.parsed (fun a => Offer.memory a.d Offer.unavailable) :=
    raw.right.left.pair ((WordQuery.const FrontierInput.parsed [false]).pair empty)
  let fold := (init.pair (trialRows L)).mapOutput Offer.foldMachine
    (fun a => Offer.runs_foldMachine a.d (trials a L) Offer.unavailable)
  fold.right

private def pricedWord : WordQuery FrontierInput.parsed FrontierInput.word :=
  let raw := WordQuery.id FrontierInput.parsed
  (raw.left.append (raw.right.left.append (raw.right.right.left.append (raw.right.right.right.left.append
    (raw.right.right.right.right.left.append raw.right.right.right.right.right))))).castOutput fun a => by
      simp only [FrontierInput.word,FrontierInput.trailing,guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

@[expose] def frontierAvailable : Prop := ∃ H : Edges a.G, FrontierInput.joinMachine.runs a.word (true :: setWord H)

@[expose] def frontierOffer : Offer a.G :=
  if h : frontierAvailable a then ⟨true,Classical.choose h⟩ else Offer.unavailable

lemma frontier_flag : (frontierOffer a).valid = decide (frontierAvailable a) := by
  by_cases h : frontierAvailable a <;> simp [frontierOffer,h,Offer.unavailable]

lemma frontier_spec :
    FrontierInput.joinMachine.runs a.word ((frontierOffer a).valid ::
      if (frontierOffer a).valid then setWord (frontierOffer a).bought else []) ∧
    ((frontierOffer a).valid = true → a.G.statePurchase a.C a.X (frontierOffer a).bought) := by
  rcases a.solve with ⟨hRun,_⟩ | ⟨H,hRun,hState,_⟩
  · have hN : ¬ frontierAvailable a := by
      rintro ⟨H,hH⟩
      have he := Machine.runs_unique _ hRun hH
      exact Bool.noConfusion (List.cons.inj he).1
    simp [frontierOffer,hN,Offer.unavailable,hRun]
  · have h : frontierAvailable a := ⟨H,hRun⟩
    rw [frontierOffer,dite_eq_left h]
    refine ⟨Classical.choose_spec h,fun _ => ?_⟩
    have he := Machine.runs_unique _ hRun (Classical.choose_spec h)
    have hE : H = Classical.choose h := setWord_injective (List.cons.inj he).2
    exact hE ▸ hState

lemma frontier_comparison {F : Finset (Shore a.G)} {B : Edges a.G}
    (hF : a.G.frontier a.d a.C a.X a.table F) (hB : a.G.joinsFrontier a.C a.X F B) :
    (frontierOffer a).valid = true ∧
      (a.G.cost a.d (frontierOffer a).bought : ℝ) ≤
        (∑ D ∈ F,a.G.stopPrice a.d a.C a.X a.table D) +
          2500 * (∑ e ∈ a.G.interCluster a.C F, (a.d e : ℝ)*realPoint a.g e) + 2500*a.G.cost a.d B := by
  rcases a.solve with ⟨_,hNo⟩ | ⟨H,hRun,_,hCost⟩
  · exact (hNo ⟨F,B,hF,hB⟩).elim
  · have h : frontierAvailable a := ⟨H,hRun⟩
    rw [frontierOffer,dite_eq_left h]
    have he := Machine.runs_unique _ hRun (Classical.choose_spec h)
    have hE : H = Classical.choose h := setWord_injective (List.cons.inj he).2
    exact ⟨rfl,hE ▸ hCost F B hF hB⟩

private def frontierQuery : WordQuery FrontierInput.parsed (fun a => (frontierOffer a).word) := by
  let raw := WordQuery.id FrontierInput.parsed
  let ans := pricedWord.mapOutput FrontierInput.joinMachine (fun a => (frontier_spec a).1)
  let flag := ans.mapOutput Machine.firstBit (fun a => Machine.runs_firstBit _ _)
  let yes := ans.machine.compose Machine.dropBit
  let X : WordQuery FrontierInput.parsed (fun a => setWord a.X) := raw.right.right.right.right.left
  let empty := X.diffMask X
  let payload : WordQuery FrontierInput.parsed (fun a => setWord (frontierOffer a).bought) := by
    refine ⟨flag.machine.chooseQuery yes empty.machine,fun a => ?_⟩
    apply Machine.runs_chooseQuery _ _ _ (flag.runs a)
    · intro hm
      have h := Machine.runs_compose _ _ _ _ _ (ans.runs a)
        (Machine.runs_dropBit (frontierOffer a).valid (if (frontierOffer a).valid then setWord (frontierOffer a).bought else []))
      simpa only [hm,ite_true] using h
    · intro hm
      have hN : ¬ frontierAvailable a := fun h => by
        have hTrue := (frontier_flag a).trans (decide_eq_true h)
        rw [hm] at hTrue
        contradiction
      simp only [frontierOffer,dite_eq_right hN,Offer.unavailable]
      simpa only [sdiff_self,bot_eq_empty] using empty.runs a
  exact flag.pair payload

@[expose] def offer : Offer a.G := Offer.better a.d (frontierOffer a) (bounded a L)

lemma offer_valid (h : (offer a L).valid = true) : a.G.statePurchase a.C a.X (offer a L).bought := by
  rcases Offer.better_eq a.d (frontierOffer a) (bounded a L) with he | he
  · change offer a L = frontierOffer a at he
    rw [he] at h ⊢
    exact (frontier_spec a).2 h
  · change offer a L = bounded a L at he
    rw [he] at h ⊢
    exact bounded_valid a L h

def offerQuery : WordQuery FrontierInput.parsed (fun a => (offer a L).word) :=
  let raw := WordQuery.id FrontierInput.parsed
  let args : WordQuery FrontierInput.parsed
      (fun a => (⟨a.G,a.d,frontierOffer a,bounded a L⟩ : Offer.Choice).context) :=
    frontierQuery.pair (raw.right.left.pair (boundedQuery L))
  args.pipe (Offer.choose.reindex (fun a : FrontierInput => ⟨a.G,a.d,frontierOffer a,bounded a L⟩))

end LocalAssembly
end WeightedECSS.Assembly
