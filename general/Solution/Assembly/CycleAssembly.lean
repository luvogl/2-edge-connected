module

public import Solution.Assembly.TableComparison
import Solution.Ascending.EligibilityEncoding
import Solution.Relaxation.IntegralPoints
import Solution.Machines.RecordProducts
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Mathlib.Tactic

/-! Read the cheapest root state and obtain the comparison bound from
the accumulated charge over the flagged merge owners. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

namespace Assembly.StatePool

variable {a : AssemblyBase} (p : StatePool a)

@[expose] def rootOffer (t : State a.G) : Offer a.G := ⟨decide (t.cluster = univ),t.bought⟩

@[expose] def rootOffers : List (Offer a.G) := p.table.map (rootOffer (a := a))

@[expose] def bestRoot : Offer a.G := Offer.fold a.d Offer.unavailable p.rootOffers

lemma best_root_feasible (h : p.bestRoot.valid = true) : a.G.feasible p.bestRoot.bought := by
  rcases Offer.fold_origin a.d p.rootOffers Offer.unavailable with he | hm
  · have hh : p.bestRoot.valid = false := congrArg Offer.valid he
    exact (Bool.noConfusion (hh.symm.trans h))
  · obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
    have hh : rootOffer t = p.bestRoot := he
    rw [← hh] at h ⊢
    have hC : t.cluster = univ := of_decide_eq_true h
    obtain ⟨hI,hPurchase⟩ := p.sound t ht
    have hX := hI.2.2
    rw [hC,ite_eq_left rfl] at hX
    intro W hW
    have hSub : W ⊂ (univ : Shore a.G) := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hW.2⟩
    rw [hC,hX] at hPurchase
    have hB := (hPurchase.2 W hSub hW.1).2
    simpa only [rootOffer,Frontier.virtualCross_empty,add_zero] using hB

lemma best_root_cost {t : State a.G} (ht : t ∈ p.table) (hC : t.cluster = univ) :
    p.bestRoot.valid = true ∧ a.G.cost a.d p.bestRoot.bought ≤ a.G.cost a.d t.bought :=
  Offer.fold_dominates a.d Offer.unavailable (List.mem_map.mpr ⟨t,ht,rfl⟩) (decide_eq_true hC)

private abbrev RootJob := (a : AssemblyBase) × State a.G

@[reducible] private def rootJob (r : RootJob) : Word := frameWord (stateEntry r.2) (setWord (univ : Shore r.1.G))

private def rootOfferQuery : WordQuery rootJob (fun r => (rootOffer (a := r.1) r.2).word) :=
  let raw := WordQuery.id rootJob
  (raw.left.left.equalMaskBit raw.right).pair raw.left.right.right

private abbrev PackedPool := (a : AssemblyBase) × StatePool a

private def readRoot : WordQuery (fun r : PackedPool => r.2.memory) (fun r => setWord r.2.bestRoot.bought) :=
  let raw := WordQuery.id (fun r : PackedPool => r.2.memory)
  let n := raw.left.left.vertexTicks (G := fun r : PackedPool => r.1.G)
  let m := raw.left.left.edgeTicks (G := fun r : PackedPool => r.1.G)
  let full : WordQuery _ (fun r : PackedPool => setWord (univ : Edges r.1.G)) := m.univMask
  let empty : WordQuery _ (fun r : PackedPool => setWord (∅ : Edges r.1.G)) :=
    (full.diffMask full).castOutput fun _ => by rw [sdiff_self,bot_eq_empty]
  let init : WordQuery _ (fun r : PackedPool => Offer.memory r.1.d Offer.unavailable) :=
    raw.left.right.left.pair ((WordQuery.const (fun r : PackedPool => r.2.memory) [false]).pair empty)
  let batch : WordQuery _ (fun r : PackedPool => wordBatch (r.2.rootOffers.map Offer.word)) :=
    (n.univMask.pair raw.right).mapOutput (Machine.mapSharedRecords rootOfferQuery.frame.machine) fun r => by
      have h := Machine.runs_mapSharedRecords rootOfferQuery.frame.machine (setWord (univ : Shore r.1.G)) r.2.table
        stateEntry (fun t => batchEntryWord (rootOffer (a := r.1) t).word) (fun t _ => rootOfferQuery.frame.runs ⟨r.1,t⟩)
      simpa only [rootOffers,wordBatch,List.map_map,List.flatMap_map,Function.comp_def] using h
  let finish := (init.pair batch).mapOutput Offer.foldMachine (fun r => Offer.runs_foldMachine r.1.d r.2.rootOffers Offer.unavailable)
  finish.right.right

end Assembly.StatePool

namespace Assembly

private structure AssemblyRequest extends BoxedInput where
  normal : G.normal
  enough : 2 ≤ G.n
  hPrice : ∀ e, 0 ≤ d e

namespace AssemblyRequest

@[reducible] private def word (x : AssemblyRequest) : Word := x.toBoxedInput.word

@[reducible] private def base (x : AssemblyRequest) : AssemblyBase :=
  ⟨x.G,x.d,x.toBoxedInput.guide,x.hN,x.hPrice,x.normal,x.toBoxedInput.solution_spec.2.2.1⟩

private def prepare : WordQuery (fun x : AssemblyRequest => x.word) (fun x => x.base.parsed) :=
  let raw := BoxedInput.parse.reindex AssemblyRequest.toBoxedInput
  let g := raw.pipe (BoxedInput.guideQuery.reindex AssemblyRequest.toBoxedInput)
  raw.left.pair (raw.right.pair g)

private def algorithm (L : ℕ) : WordQuery (fun x : AssemblyRequest => x.word) (fun x => setWord (x.base.complete L).bestRoot.bought) :=
  let p := prepare.pipe ((AssemblyBase.completeQuery L).reindex base)
  p.pipe (StatePool.readRoot.reindex (fun x : AssemblyRequest => ⟨x.base,x.base.complete L⟩))

private lemma optimum_le (x : AssemblyRequest) (O : Edges x.G) (hO : x.G.integral O) :
    x.G.dot x.d (realPoint x.base.g) ≤ x.G.dot x.d (x.G.incidence O) := by
  let g : Guide x.G := fun e => if e ∈ O then 1 else 0
  have he : realPoint g = x.G.incidence O := by
    funext e
    by_cases h : e ∈ O <;> simp [realPoint,g,incidence,h]
  have hB := (x.G.ordinary_incidence hO).1
  have h := x.toBoxedInput.solution_spec.2.2.2 g (he.symm ▸ hB)
  rwa [he] at h

private theorem assembly_correct (q : ℝ) (hq : 1 < q) (hq' : q ≤ 2) (L : ℕ) (hl : 2 ≤ L)
    (x : AssemblyRequest) (hD : x.G.spaced x.d q) :
    ∃ H, (algorithm L).machine.runs x.word (setWord H) ∧ x.G.feasible H ∧
      ∀ O, x.G.integral O → x.G.priceRow q L x.d H (x.G.incidence O) := by
  let p := x.base.complete L
  let initial : ComparisonData x.base := ⟨q,hq,hq',L,hl,hD,univ,x.feasible,subset_univ _⟩
  obtain ⟨t,ht,hC,_,_⟩ := initial.root_witness x.enough
  have hOK := (p.best_root_cost ht hC).1
  refine ⟨p.bestRoot.bought,(algorithm L).runs x,p.best_root_feasible hOK,?_⟩
  intro O hO
  let c : ComparisonData x.base := ⟨q,hq,hq',L,hl,hD,O,hO⟩
  obtain ⟨t,ht,hCl,_,hCost⟩ := c.root_witness x.enough
  have hBound := ((Rat.cast_le (K := ℝ)).mpr (p.best_root_cost ht hCl).2).trans hCost
  rw [c.charge.root_limit] at hBound
  have hCharge := c.charge.flagged_budget
  have hDopt : c.charge.a.defect c.charge.u ≤ c.charge.a.defect c.charge.y := by
    unfold PricedHierarchy.defect
    exact sub_le_sub_right (x.optimum_le O hO) _
  have hLambda : 0 ≤ 10^7 * (L : ℝ) / (q-1) := by positivity
  have hGap := mul_le_mul_of_nonneg_left (add_le_add hDopt (le_refl (c.charge.a.defect c.charge.y)))
    (show 0 ≤ 10^7 * (c.charge.L : ℝ) / (c.charge.q-1) from hLambda)
  unfold priceRow
  change (x.G.cost x.d p.bestRoot.bought : ℝ) ≤ x.G.dot x.d (x.G.incidence O) +
    10^4 * x.G.heavyWeight x.d L + 2*(10^7 * (L : ℝ)/(q-1)) * c.charge.a.defect c.charge.y
  change 2500 * c.charge.flaggedPrice c.charge.u + 2502 * c.charge.flaggedPrice c.charge.y ≤
    10^4 * x.G.heavyWeight x.d L + (10^7*(L : ℝ)/(q-1)) *
      (c.charge.a.defect c.charge.u + c.charge.a.defect c.charge.y) at hCharge
  change (10^7*(L : ℝ)/(q-1)) * (c.charge.a.defect c.charge.u+c.charge.a.defect c.charge.y) ≤
    (10^7*(L : ℝ)/(q-1)) * (c.charge.a.defect c.charge.y+c.charge.a.defect c.charge.y) at hGap
  change (x.G.cost x.d p.bestRoot.bought : ℝ) ≤ x.G.dot x.d (x.G.incidence O) +
    2500 * c.charge.flaggedPrice c.charge.u + 2502 * c.charge.flaggedPrice c.charge.y at hBound
  linarith only [hBound,hCharge,hGap]

end AssemblyRequest

end Assembly

/-- Assemble a state at the root and compare its price with any integral solution. -/
theorem cycle_assembly (q : ℝ) (hq : 1 < q) (hq' : q ≤ 2) (L : ℕ) (hl : 2 ≤ L) :
    ∃ M : Machine, ∀ (G : Graph) (d : Guide G),
      G.normal → G.feasible univ → 1 < G.k → G.spaced d q →
      ∃ H, M.runs (graphWord G ++ guideWord d) (setWord H) ∧ G.feasible H ∧
        ∀ O, G.integral O →
          let y := G.incidence O
          let lambda := 10^7 * (L : ℝ) / (q - 1)
          (G.cost d H : ℝ) ≤ G.dot d y + 10^4 * G.heavyWeight d L +
            2*lambda*(G.dot d y - G.mst d) := by
  refine ⟨(Assembly.AssemblyRequest.algorithm L).machine,?_⟩
  intro G d hNorm hFeas hK hD
  have hk : G.k ≤ G.n := by
    unfold k components
    exact (card_image_le (s := (univ : Shore G))).trans_eq (by simp)
  have hn : 2 ≤ G.n := by omega
  let x : Assembly.AssemblyRequest := ⟨⟨G,d,by omega,hFeas⟩,hNorm,hn,fun e => (hD.1 e).1⟩
  exact Assembly.AssemblyRequest.assembly_correct q hq hq' L hl x hD

end WeightedECSS
