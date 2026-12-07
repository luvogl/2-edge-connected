module

public import Solution.Surplus.PurchaseMachine
import Solution.Surplus.BackupMachine
import Solution.Surplus.CandidateMachine
import Solution.Surplus.Choices
import Solution.Surplus.CoupledBenchmark
import Solution.Surplus.JoinCandidate
import Solution.Surplus.JoinPricing
import Solution.Surplus.JoinSelection
import Solution.Surplus.ScaleEncoding
import Solution.Surplus.Selection
import Solution.Surplus.TreeBackups
import Solution.Surplus.TreeJoin
import Solution.Graph.Connectivity
import Solution.Graph.ExteriorEncoding
import Solution.Graph.Parity
import Solution.Graph.PathDegreeWords
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Solution.Normalization.Optimum
import Solution.Rounding.Decision

/-! The algorithm for bounded positive surpluses. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

namespace UnitSurplusInput

private structure TreeJob where
  a : UnitSurplusInput
  B : Edges a.G
  hB : a.G.surplus.purchase B

namespace TreeJob

private abbrev G₀ (x : TreeJob) := x.a.G
private def allowed (x : TreeJob) : Edges x.G₀ := x.G₀.surplus.free ∪ x.B
private def tree (x : TreeJob) : Edges x.G₀ := x.G₀.forestScan x.allowed ∅

private def purchasedWord (x : TreeJob) : Word := frameWord (setWord x.B) x.a.word

private def readyWord (x : TreeJob) : Word :=
  frameWord (frameWord x.a.word (setWord x.B)) (frameWord (setWord x.allowed) (setWord x.tree))

private def prepare : WordQuery purchasedWord readyWord :=
  let f := WordQuery.id purchasedWord
  let free := f.right.pipe (freeMask.reindex TreeJob.a)
  let allowed := free.unionMask f.left
  let tree := (f.right.pair allowed).pipe (treeQuery.reindex fun x : TreeJob => (⟨x.G₀,x.allowed⟩ : TreeInput))
  (f.right.pair f.left).pair (allowed.pair tree)

private def backData (x : TreeJob) : BackupInput :=
  ⟨x.G₀,x.allowed,x.tree,x.a.graph.twoVertices,x.hB.2,(scanned_tree x.G₀ x.allowed x.hB.2).2⟩

private def backupQuery : WordQuery readyWord (fun x => wordBatch (List.ofFn fun e : E x.G₀ => setWord {x.backData.pick e})) :=
  let f := WordQuery.id readyWord
  let opts := f.right.left.subtractMask f.right.right
  ((f.left.left.pair (opts.pair f.right.right))).pipe (BackupInput.backupsTable.reindex backData)

private theorem back_spec (x : TreeJob) : x.G₀.backups x.B x.tree x.backData.pick :=
  ⟨x.backData.tree,(scanned_tree x.G₀ x.allowed x.hB.2).1,x.hB.1,x.backData.pick_spec⟩

private def priceInput (x : TreeJob) : JoinPriceInput := ⟨x.a.graph,x.B,x.a.minimum⟩

private def joinSelection (x : TreeJob) : JoinSelection :=
  let a := x.priceInput
  ⟨⟨a.roundedGraph,x.a.graph.twoVertices⟩,x.G₀.odd x.tree,a.roundCost,fun _ => rfl,a.roundCost_pos,a.roundCost_bounded⟩

private def joinWire : WordQuery readyWord (fun x => x.joinSelection.word) :=
  let f := WordQuery.id readyWord
  let graph := f.left.pipe (JoinPriceInput.roundedGraphQuery.reindex priceInput)
  let odd := (f.left.left.pair f.right.right).pipe (oddDegreeMask.reindex fun x : TreeJob =>
    (⟨x.G₀,x.tree⟩ : MarkedInput))
  graph.pair odd

private def join : Machine := joinWire.machine.compose JoinSelection.findJoin

private lemma runs_join (x : TreeJob) : ∃ J : Edges x.G₀,
    x.priceInput.roundedGraph.minJoin univ (x.G₀.odd x.tree) x.priceInput.roundCost J ∧ join.runs (readyWord x) (setWord J) := by
  let a := x.joinSelection
  have hEven : Even a.terminals.card := even_card_odd x.G₀ x.tree
  have hT : a.G.odd x.tree = a.terminals := rfl
  have hCost : a.G.joinWeight a.cost x.tree ≤ joinCap a.G.m := by
    change (∑ e ∈ x.tree, x.priceInput.roundCost e) ≤ joinCap x.G₀.m
    have h (e : E x.G₀) (he : e ∈ x.tree) : x.priceInput.roundCost e = joinScale x.G₀.m :=
      x.priceInput.roundCost_tree rfl x.back_spec e he
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
    have hcard : x.tree.card ≤ x.G₀.m := by simpa only [Fintype.card_fin] using card_le_univ x.tree
    change x.tree.card * joinScale x.G₀.m ≤ joinCap x.G₀.m
    rw [joinCap,mul_comm (joinScale x.G₀.m)]
    exact Nat.mul_le_mul_right _ (hcard.trans (Nat.le_succ _))
  obtain ⟨J,hJ,hRun⟩ := a.runs_findJoin hEven x.tree hT hCost
  exact ⟨J,hJ,Machine.runs_compose _ _ _ _ _ (joinWire.runs x) hRun⟩

private def candidateMachine : Machine :=
  let f := WordQuery.id readyWord
  let graph := f.left.left.machine
  let tree := f.right.right.machine
  (graph.pairOutput (tree.pairOutput (join.pairOutput backupQuery.machine))).compose SurplusCandidates.betterQuery.machine

private lemma candidate_bound (x : TreeJob) (K : ℚ) (hK : 1 ≤ K) (hf : x.G₀.feasible univ)
    {N : Graph} (R : Reduction x.G₀.surplus N) (hR : R.valid x.G₀.surplus) (hN : N.normal K)
    (hBprice : ∀ u v, x.G₀.surplusPair R K u v →
      (x.G₀.surplus.price x.B : ℝ) ≤ (2-sigma K)*x.G₀.surplus.spend u univ)
    (J : Edges x.G₀) (hJ : x.priceInput.roundedGraph.minJoin univ (x.G₀.odd x.tree) x.priceInput.roundCost J) :
    let a : SurplusCandidates := ⟨x.G₀,x.tree,J,x.backData.pick⟩
    x.G₀.feasible a.better ∧ (x.G₀.price a.better : ℝ) ≤ (2-sigma K/2)*x.G₀.opt := by
  let G := x.G₀
  let a : SurplusCandidates := ⟨G,x.tree,J,x.backData.pick⟩
  have hn := x.a.graph.twoVertices
  have hm := x.a.minimum
  have hb := x.back_spec
  have ho : G.odd J = G.odd x.tree := hJ.2.1
  have hFirst := tree_plus_backups G hn hm x.B x.tree x.backData.pick hb
  have hSecond := join_candidate_feasible G hb ho
  have hBetter := a.better_spec hFirst.1 hSecond
  obtain ⟨z,hz,hopt⟩ := surplus_lp_bound G N K hK hn hf hm R hR hN
  obtain ⟨u,v,huv,hval⟩ := hz.1
  obtain ⟨D,hD⟩ := G.exists_cheapest_join x.B x.tree
  have hTemp := (x.priceInput.roundCost_join_bound rfl hb hJ D hD.1).trans
    (by linarith only [temporary_le_half_fractional G hm u huv.1.1 hD] :
      (G.temporary x.B D : ℝ)+1/4 ≤ G.z u/2 + 1/4)
  change (G.temporary x.B J : ℝ) ≤ G.z u/2+1/4 at hTemp
  have hB := hBprice u v huv
  let Z := G.surplus.spend u univ
  have hnz : (G.n : ℝ) ≤ z-Z := hval ▸ vertex_lower_bound G hn hm u huv.1.1
  have hσ := sigma_pos hK
  have hσ' := sigma_upper hK
  have hβ : (0 : ℝ) ≤ 2-(sigma K : ℝ)/2 := by linarith
  refine ⟨hBetter.1,?_⟩
  change (G.price a.better : ℝ) ≤ (2-(sigma K : ℝ)/2)*G.opt
  apply le_trans ?_ (mul_le_mul_of_nonneg_left hopt hβ)
  have h₁ : (G.price a.better : ℝ) ≤ G.price a.first := by exact_mod_cast hBetter.2.1
  have h₂ : (G.price a.better : ℝ) ≤ G.price a.second := by exact_mod_cast hBetter.2.2
  change (G.surplus.price x.B : ℝ) ≤ (2-(sigma K : ℝ))*Z at hB
  by_cases hZ : z/2 ≤ Z
  · have hCost : (G.price a.first : ℝ) ≤ 2*((G.n : ℝ)-1)+G.surplus.price x.B := by exact_mod_cast hFirst.2
    have hGain := mul_le_mul_of_nonneg_left hZ hσ.le
    linarith only [h₁,hCost,hB,hnz,hGain]
  · have hα : 0 ≤ (1 : ℝ)-(sigma K : ℝ) := by linarith
    have hGain := mul_le_mul_of_nonneg_left (le_of_not_ge hZ) hα
    have hCost : (G.price a.second : ℝ) ≤ (G.n : ℝ)-1+G.temporary x.B J+G.surplus.price x.B :=
      join_candidate_price G hn hm hb
    rw [hval] at hTemp
    linarith only [h₂,hCost,hTemp,hB,hnz,hGain]

end TreeJob

open TreeJob

def solve (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let bought := (purchase K hK).pairOutput Machine.identityWord
  (bought.compose prepare.machine).compose candidateMachine

theorem runs_solve (a : UnitSurplusInput) (K : ℚ) (hK : 1 ≤ K) (hf : a.G.feasible univ)
    (hBound : a.G.surplus.bounded K) :
    ∃ H, (solve K hK).runs a.word (setWord H) ∧ a.G.feasible H ∧ (a.G.price H : ℝ) ≤ (2-sigma K/2)*a.G.opt := by
  obtain ⟨B,hBuy,hB,⟨N,R,hR,hN⟩,hPrice⟩ := a.runs_purchase K hK hf hBound
  let x : TreeJob := ⟨a,B,hB⟩
  obtain ⟨J,hJ,hRun⟩ := runs_join x
  let candidates : SurplusCandidates := ⟨a.G,x.tree,J,x.backData.pick⟩
  have h₁ := Machine.runs_pairOutput _ _ _ _ _ hRun (backupQuery.runs x)
  let f := WordQuery.id readyWord
  have h₂ := Machine.runs_pairOutput _ _ _ _ _ (f.right.right.runs x) h₁
  have h₃ := Machine.runs_pairOutput _ _ _ _ _ (f.left.left.runs x) h₂
  have hResult := Machine.runs_compose _ _ _ _ _ h₃ (SurplusCandidates.betterQuery.runs candidates)
  have hPrep := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
    hBuy (Machine.runs_identityWord a.word)) (prepare.runs x)
  exact ⟨candidates.better,Machine.runs_compose _ _ _ _ _ hPrep hResult,
    candidate_bound x K hK hf R hR hN (hPrice N R hR hN) J hJ⟩

end UnitSurplusInput

/-- thm:surplus. The positive-surplus ratio is vacuous when all costs coincide. -/
theorem bounded_surpluses (K : ℚ) (hK : 1 ≤ K) :
    ∃ M : Machine, ∀ G : Graph, 2 ≤ G.n → G.feasible univ → (∀ e, 0 < G.c e) →
      G.surplus.bounded K → ∃ H, M.runs (graphWord G) (setWord H) ∧ G.feasible H ∧
        (G.price H : ℝ) ≤ (2 - sigma K / 2) * G.opt := by
  refine ⟨PositivePriceInput.unitGraphQuery.machine.compose (UnitSurplusInput.solve K hK),?_⟩
  intro G hn hf hp hb
  let u : V G := ⟨0,by omega⟩
  let v : V G := ⟨1,hn⟩
  have hproper : G.proper {u} := ⟨singleton_nonempty _,fun h => by
    have hv : v ∈ ({u} : Shore G) := h.symm ▸ mem_univ v
    have he := congrArg Fin.val (mem_singleton.mp hv)
    cases he⟩
  have hne : (univ : Edges G).Nonempty :=
    (card_pos.mp ((by decide : 0 < 2).trans_le (hf {u} hproper))).mono (subset_univ _)
  let p : PositivePriceInput := ⟨G,hne,hp⟩
  let a : UnitSurplusInput := ⟨⟨p.unitGraph,hn⟩,p.unitGraph_minimum⟩
  obtain ⟨H,hRun,hFeas,hCost⟩ := a.runs_solve K hK hf (p.unitGraph_bounded K hb)
  refine ⟨H,Machine.runs_compose _ _ _ _ _ (PositivePriceInput.unitGraphQuery.runs p) hRun,hFeas,?_⟩
  obtain ⟨F,hF,hOpt⟩ := opt_attained G hf
  let s := G.minCost⁻¹
  have hs : 0 < s := inv_pos.mpr p.minimum_pos
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hScale (A : Edges G) : (a.G.price A : ℝ) = (s : ℝ)*(G.price A : ℝ) := by
    exact_mod_cast price_scaleCosts G s hs.le A
  have hopt : a.G.opt ≤ (s : ℝ)*G.opt := by
    have h := opt_le_price a.G (show a.G.feasible F from hF)
    rwa [hScale F,hOpt] at h
  have hα : (0:ℝ) ≤ 2-(sigma K : ℝ)/2 := by linarith [sigma_upper hK]
  apply le_of_mul_le_mul_left _ hs'
  rw [← hScale H]
  calc
    _ ≤ (2-(sigma K : ℝ)/2)*a.G.opt := hCost
    _ ≤ (2-(sigma K : ℝ)/2)*((s:ℝ)*G.opt) := mul_le_mul_of_nonneg_left hopt hα
    _ = _ := by ring

end BoundedWeights
