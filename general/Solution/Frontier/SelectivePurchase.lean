module

public import Solution.Frontier.BoxedPurchase
public import Solution.Frontier.AttachmentPurchase
public import Solution.Frontier.TreeLeaf
import Solution.Optimization.AllowedTrees
import Solution.Graph.QueryOperations
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphValues
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Purchase a quotient with edge redundancy and connectivity after the
deletion of every protected vertex. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

private structure QuotientPurchase where
  G : Graph
  terminals : Shore G

private def QuotientPurchase.word (a : QuotientPurchase) : Word := frameWord (graphWord a.G) (setWord a.terminals)

private structure ConnectedPurchase where
  input : QuotientPurchase
  bought : Edges input.G

private def ConnectedPurchase.word (a : ConnectedPurchase) : Word := frameWord a.input.word (setWord a.bought)

private def chooseTree : WordQuery ConnectedPurchase.word (fun a =>
    frameWord (graphWord a.input.G) (frameWord (setWord a.bought) (setWord (∅ : Edges a.input.G)))) :=
  let raw := WordQuery.id ConnectedPurchase.word
  let empty := (raw.right.diffMask raw.right).castOutput (right := fun a => setWord (∅ : Edges a.input.G))
    (fun _ => by rw [sdiff_self]; rfl)
  raw.left.left.pair (raw.right.pair empty)

private structure BoughtTree where
  a : ConnectedPurchase
  T : Edges a.input.G
  isTree : a.input.G.tree T

private def BoughtTree.word (a : BoughtTree) : Word := frameWord a.a.word (setWord a.T)

private def leafRequest : WordQuery BoughtTree.word (fun a => frameWord (graphWord a.a.input.G) (setWord a.T)) :=
  let raw := WordQuery.id BoughtTree.word
  raw.left.left.left.pair raw.right

private structure RootedBoughtTree where
  a : BoughtTree
  r : V a.a.input.G

private def RootedBoughtTree.word (a : RootedBoughtTree) : Word := frameWord a.a.word (ticks a.r)

private def RootedBoughtTree.attach (a : RootedBoughtTree) : AttachmentInput :=
  ⟨⟨a.a.a.input.G,a.a.T,a.r,a.a.isTree⟩,a.a.a.input.terminals,a.a.a.input.G.c⟩

private def finishRequest : WordQuery RootedBoughtTree.word (fun a => a.attach.word) :=
  let raw := WordQuery.id RootedBoughtTree.word
  let graph := raw.left.left.left.left
  let prices : WordQuery RootedBoughtTree.word (fun a => vectorWord a.a.a.input.G.c) :=
    graph.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil] using Machine.runs_graphPriceVector a.a.a.input.G [])
  (graph.pair (raw.right.pair raw.left.right)).pair (raw.left.left.left.right.pair prices)

private def rooting : Machine :=
  Machine.identityWord.pairOutput (leafRequest.machine.compose MachineLeaf)

private def completePurchase : Machine :=
  let initial := (WordQuery.id RootedBoughtTree.word).left.left.right.machine
  (initial.pairOutput (finishRequest.machine.compose MachineAttachment)).compose (Machine.zipMasks (· || ·))

def MachineSelective : Machine :=
  let boxed := ((WordQuery.id QuotientPurchase.word).left.machine).compose MachineBoxed
  let tree := chooseTree.machine.compose Machine.minimumAllowedTree
  let start := Machine.identityWord.pairOutput boxed
  let withTree := Machine.identityWord.pairOutput tree
  (start.compose withTree).compose (rooting.compose completePurchase)

private lemma deleted_opposite_cut {G : Graph} (A : Edges G) (v : V G) (S : Shore G) (hV : v ∉ S) :
    deleteCut G A v (univ.erase v \ S) = deleteCut G A v S := by
  ext e
  constructor <;> intro he
  all_goals
    obtain ⟨ha,h₁,h₂,hc⟩ := mem_deleteCut_iff.mp he
    apply mem_deleteCut_iff.mpr
    refine ⟨ha,h₁,h₂,?_⟩
    simp only [mem_sdiff,mem_erase,mem_univ,and_true,h₁,h₂,true_and] at *
    tauto

theorem selective_purchase (G : Graph) (P : Shore G) (g x : Guide G) (hn : 2 ≤ G.n)
    (hg : G.boxed (realPoint g)) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hCut : ∀ v ∈ P, ∀ S : Shore G, S.Nonempty → v ∉ S → (∃ w, w ≠ v ∧ w ∉ S) →
      (1 : ℚ) ≤ ∑ e ∈ deleteCut G univ v S, x e) :
    ∃ B, MachineSelective.runs (frameWord (graphWord G) (setWord P)) (setWord B) ∧ G.integral B ∧
      (G.price B : ℝ) ≤ 2*G.z (realPoint g) + 2*G.z (realPoint x) ∧
      ∀ v ∈ P, ∀ S : Shore G, S.Nonempty → v ∉ S → (∃ w, w ≠ v ∧ w ∉ S) → (deleteCut G B v S).Nonempty := by
  let a : QuotientPurchase := ⟨G,P⟩
  obtain ⟨B,hB,hBI,hBCost⟩ := boxed_purchase G g (by omega) hg
  let b : ConnectedPurchase := ⟨a,B⟩
  have hConn (u v : V G) : G.joined B u v := by
    intro S hS
    exact card_pos.mp ((by decide : 0 < 2).trans_le (hBI.1 S ⟨⟨u,hS.1⟩,fun h => hS.2 (h.symm ▸ mem_univ v)⟩))
  obtain ⟨T,hT,hTree,_,hTB,_⟩ := Machine.runs_minimumAllowedTree G B ∅ (by omega)
    (by simp [forest]) (empty_subset _) (by simp) hConn
  let c : BoughtTree := ⟨b,T,hTree⟩
  obtain ⟨r,hR,hLeaf⟩ := runs_leaf hTree hn
  let d : RootedBoughtTree := ⟨c,r⟩
  have hAt : ∀ v ∈ P, v ≠ r → ∀ S : Shore G, S.Nonempty → r ∉ S → v ∉ S →
      (1 : ℚ) ≤ ∑ e ∈ deleteCut G univ v S, x e :=
    fun v hv hne S hS hr hV => hCut v hv S hS hV ⟨r,Ne.symm hne,hr⟩
  obtain ⟨J,hJ,hPrice,hDeletions⟩ := attachment_purchase d.attach x hx G.nonneg hAt
  change Edges G at J
  change G.cost G.c J ≤ 2 * ∑ e, G.c e * x e at hPrice
  have hInit : ((WordQuery.id QuotientPurchase.word).left.machine.compose MachineBoxed).runs a.word (setWord B) :=
    Machine.runs_compose _ _ _ _ _ ((WordQuery.id QuotientPurchase.word).left.runs a) hB
  have hStart := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord a.word) hInit
  have hLoad : (chooseTree.machine.compose Machine.minimumAllowedTree).runs b.word (setWord T) :=
    Machine.runs_compose _ _ _ _ _ (chooseTree.runs b) hT
  have hWith := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord b.word) hLoad
  have hSelect : (leafRequest.machine.compose MachineLeaf).runs c.word (ticks r) :=
    Machine.runs_compose _ _ _ _ _ (leafRequest.runs c) hR
  have hRoot : rooting.runs c.word d.word := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord c.word) hSelect
  have hAug := Machine.runs_compose _ _ _ _ _ (finishRequest.runs d) hJ
  have hFlags := Machine.runs_zipMasks (· || ·) (setWord B) (setWord J) (by simp [setWord])
  rw [zipMasks_setWord _ _ _ (B ∪ J) (by simp [Bool.decide_or])] at hFlags
  have hFinal : completePurchase.runs d.word (setWord (B ∪ J)) := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ ((WordQuery.id RootedBoughtTree.word).left.left.right.runs d) hAug) hFlags
  refine ⟨B ∪ J,Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hStart hWith)
    (Machine.runs_compose _ _ _ _ _ hRoot hFinal),
    ⟨fun S hS => (hBI.1 S hS).trans (card_le_card (G.cut_mono subset_union_left S)),hBI.2.trans subset_union_left⟩,?_,?_⟩
  · have hJ' : (G.price J : ℝ) ≤ 2*G.z (realPoint x) := by
      have hh : (G.price J : ℝ) ≤ ((2*(∑ e, G.c e*x e) : ℚ) : ℝ) := Rat.cast_le.mpr hPrice
      simpa only [price,cost,Rat.cast_mul,Rat.cast_sum,Rat.cast_ofNat,z,spend,realPoint] using hh
    have he : G.price (B ∪ J) ≤ G.price B + G.price J := by
      have hh := sum_union_inter (s₁ := B) (s₂ := J) (f := G.c)
      change G.price (B ∪ J) + G.price (B ∩ J) = G.price B + G.price J at hh
      exact (le_add_of_nonneg_right (sum_nonneg fun e _ => G.nonneg e)).trans_eq hh
    exact (Rat.cast_le.mpr he).trans (by push_cast; exact add_le_add hBCost hJ')
  · intro v hv S hS hV hOut
    by_cases h : v = r
    · subst v
      exact (leaf_delete_connected hTree hLeaf S hS hV hOut).mono (deleteCut_mono (hTB.trans subset_union_left) r S)
    have hTBJ : T ∪ J ⊆ B ∪ J := union_subset (hTB.trans subset_union_left) subset_union_right
    have hMono := deleteCut_mono hTBJ v S
    by_cases hr : r ∈ S
    · let W := (univ.erase v : Shore G) \ S
      obtain ⟨w,hwv,hws⟩ := hOut
      have hW : W.Nonempty := ⟨w,by simp [W,hwv,hws]⟩
      have hrW : r ∉ W := by simp [W,hr]
      have hvW : v ∉ W := by simp [W]
      have he : (deleteCut G (T ∪ J) v W).Nonempty := hDeletions v hv h W hW hrW hvW
      rw [deleted_opposite_cut _ _ _ hV] at he
      exact he.mono hMono
    · exact (hDeletions v hv h S hS hr hV).mono hMono

end WeightedECSS.Frontier
