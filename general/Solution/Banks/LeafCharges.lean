module

public import Solution.Banks.BlockBudget
public import Solution.Banks.BlockPruning
import Mathlib.Tactic

/-! Apply the pair and triple inequalities at the private vertices of each leaf block. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[expose] def bankDegree (weight : V → V → ℝ) (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v, weight v w

private theorem block_nonempty (S : Block G) : S.val.Nonempty := by
  apply card_pos.mp
  rcases S.property.card_two_or_three with h | h <;> omega

private def blockAnchor (S : Block G) : V :=
  if h : (S.val.filter (Articulation G)).Nonempty then h.choose
  else (block_nonempty G S).choose

private theorem blockAnchor_mem (S : Block G) : blockAnchor G S ∈ S.val := by
  unfold blockAnchor
  split
  · rename_i h
    exact (mem_filter.mp h.choose_spec).1
  · exact (block_nonempty G S).choose_spec

private def leafPrivate (S : Block G) : Finset V := S.val.erase (blockAnchor G S)

private theorem leaf_private_iff (S : Block G) (v : V) :
    v ∈ leafPrivate G S ↔ v ≠ blockAnchor G S ∧ v ∈ S.val := mem_erase

private theorem leaf_private_not_articulation (S : Block G) (hS : S ∈ leafBlocks G)
    {v : V} (hv : v ∈ leafPrivate G S) : ¬ Articulation G v := by
  intro h
  have hb : (S.val.filter (Articulation G)).Nonempty := ⟨v,mem_filter.mpr ⟨(mem_erase.mp hv).2,h⟩⟩
  have hc := (mem_filter.mp hS).2
  rw [blockSpine_right_degree G] at hc
  have hh := (card_le_one_iff.mp hc) (mem_filter.mpr ⟨(mem_erase.mp hv).2,h⟩) hb.choose_spec
  exact (mem_erase.mp hv).1 (by simpa only [blockAnchor,hb,dite_true] using hh)

private theorem private_neighbors {S : Block G} {v : V} (hv : v ∈ S.val) (hn : ¬ Articulation G v) :
    G.neighborFinset v = S.val.erase v := by
  ext u
  rw [G.mem_neighborFinset,mem_erase]
  refine ⟨fun h => ⟨h.ne.symm,?_⟩,fun h => S.property.clique hv h.2 h.1.symm⟩
  obtain ⟨T,hT,hvT,huT⟩ := adjacent_in_block G h
  have he : (⟨T,hT⟩ : Block G) = S := by
    by_contra hb
    exact hn ⟨⟨T,hT⟩,S,hb,hvT,hv⟩
  exact he ▸ huT

private theorem leaf_local (weight : V → V → ℝ) (slack deficit : V → ℝ)
    (hSym : ∀ a b, weight a b = weight b a)
    (hSlack : ∀ v, 0 ≤ slack v)
    (hDegree : ∀ v, (G.neighborFinset v).Nonempty → bankDegree G weight v = 2+2*slack v-deficit v)
    (hPair : ∀ a b, G.Adj a b → weight a b ≤ 1+slack a+slack b)
    (hTriple : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      weight a b+weight b c+weight c a ≤ 2+slack a+slack b+slack c)
    (S : Block G) (hS : S ∈ leafBlocks G) :
    1 ≤ slack (blockAnchor G S) + (∑ v ∈ leafPrivate G S, deficit v) ∧
    2 - (∑ v ∈ leafPrivate G S, deficit v) ≤ ∑ v ∈ leafPrivate G S, weight (blockAnchor G S) v := by
  classical
  let a := blockAnchor G S
  let P := leafPrivate G S
  have ha : a ∈ S.val := blockAnchor_mem G S
  have hPS : insert a P = S.val := insert_erase ha
  have hPrivate (v : V) (hv : v ∈ P) : G.neighborFinset v = S.val.erase v :=
    private_neighbors G (mem_erase.mp hv).2 (leaf_private_not_articulation G S hS hv)
  rcases S.property.card_two_or_three with hs | hs
  · have hSize : P.card = 1 := by
      change (S.val.erase a).card = 1
      rw [card_erase_of_mem ha,hs]
    obtain ⟨b,hb⟩ := card_eq_one.mp hSize
    have hb' : b ∈ P := hb.symm ▸ mem_singleton_self b
    have hbS := (mem_erase.mp hb').2
    have hne := (mem_erase.mp hb').1
    have hAdj := S.property.clique ha hbS hne.symm
    have he : G.neighborFinset b = {a} := by
      rw [hPrivate b hb',← hPS,hb]
      ext u
      simp only [mem_erase,mem_insert,mem_singleton]
      change b ≠ a at hne
      aesop
    have hDeg := hDegree b ⟨a,(G.mem_neighborFinset _ _).mpr hAdj.symm⟩
    rw [bankDegree,he,sum_singleton,hSym b a] at hDeg
    have hh := leaf_bridge_bounds (slack a) (slack b) (deficit b) (weight a b) hDeg (hPair _ _ hAdj) (hSlack b)
    change 1 ≤ slack a + ∑ v ∈ P, deficit v ∧
      2 - (∑ v ∈ P, deficit v) ≤ ∑ v ∈ P, weight a v
    simpa only [hb,sum_singleton] using hh
  · have hSize : P.card = 2 := by
      change (S.val.erase a).card = 2
      rw [card_erase_of_mem ha,hs]
    obtain ⟨b,c,hbc,hP⟩ := card_eq_two.mp hSize
    have hb : b ∈ P := hP.symm ▸ mem_insert_self _ _
    have hc : c ∈ P := hP.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hba := (mem_erase.mp hb).1
    have hca := (mem_erase.mp hc).1
    have hbS := (mem_erase.mp hb).2
    have hcS := (mem_erase.mp hc).2
    have hAB := S.property.clique ha hbS hba.symm
    have hBC := S.property.clique hbS hcS hbc
    have hCA := S.property.clique hcS ha hca
    have hNB : G.neighborFinset b = {a,c} := by
      rw [hPrivate b hb,← hPS,hP]
      ext u
      simp only [mem_erase,mem_insert,mem_singleton]
      change b ≠ a at hba
      aesop
    have hNC : G.neighborFinset c = {a,b} := by
      rw [hPrivate c hc,← hPS,hP]
      ext u
      simp only [mem_erase,mem_insert,mem_singleton]
      change c ≠ a at hca
      aesop
    have hB := hDegree b ⟨a,(G.mem_neighborFinset _ _).mpr hAB.symm⟩
    have hC := hDegree c ⟨a,(G.mem_neighborFinset _ _).mpr hCA⟩
    rw [bankDegree,hNB,sum_pair hca.symm,hSym b a] at hB
    rw [bankDegree,hNC,sum_pair hba.symm,hSym c a,hSym c b] at hC
    have hD : weight a b+weight a c+2*weight b c = 4+2*(slack b+slack c)-(deficit b+deficit c) := by
      linarith only [hB,hC]
    have hP' : weight b c ≤ 1+(slack b+slack c) := by linarith only [hPair b c hBC]
    have hT : weight a b+weight a c+weight b c ≤ 2+(slack b+slack c)+slack a := by
      linarith only [hTriple a b c hAB hBC hCA,hSym a c]
    have hh := leaf_triangle_bounds (slack a) (slack b+slack c) (deficit b+deficit c) (weight b c)
      (weight a b+weight a c) hD hP' hT
    change 1 ≤ slack a + ∑ v ∈ P, deficit v ∧
      2 - (∑ v ∈ P, deficit v) ≤ ∑ v ∈ P, weight a v
    simpa only [hP,sum_pair hbc] using hh

theorem leaf_blocks_bound (weight : V → V → ℝ) (slack deficit : V → ℝ)
    (hWeight : ∀ a b, G.Adj a b → 0 ≤ weight a b)
    (hSym : ∀ a b, weight a b = weight b a)
    (hSlack : ∀ v, 0 ≤ slack v) (hDeficit : ∀ v, 0 ≤ deficit v)
    (hDegree : ∀ v, (G.neighborFinset v).Nonempty → bankDegree G weight v = 2+2*slack v-deficit v)
    (hPair : ∀ a b, G.Adj a b → weight a b ≤ 1+slack a+slack b)
    (hTriple : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      weight a b+weight b c+weight c a ≤ 2+slack a+slack b+slack c) :
    ((leafBlocks G).card : ℝ) ≤ 2 * ((∑ v, slack v) + ∑ v, deficit v) := by
  classical
  let L := leafBlocks G
  let a := blockAnchor G
  let P := leafPrivate G
  let I (S : Block G) := ∑ v ∈ P S, weight (a S) v
  have hDis : (L : Set (Block G)).PairwiseDisjoint P := by
    intro S hS T hT hn
    apply disjoint_left.mpr
    intro v hvS hvT
    have hNon := leaf_private_not_articulation G S hS hvS
    exact hNon ⟨S,T,hn,(mem_erase.mp hvS).2,(mem_erase.mp hvT).2⟩
  refine leaf_block_count univ L a P slack deficit I (fun _ _ => mem_univ _)
    (fun _ _ => subset_univ _) hDis (fun v _ => hSlack v) (fun v _ => hDeficit v)
    (fun S hS => (leaf_local G weight slack deficit hSym hSlack hDegree hPair hTriple S hS).1)
    (fun S hS => (leaf_local G weight slack deficit hSym hSlack hDegree hPair hTriple S hS).2) ?_
  intro v _
  let M := L.filter fun S => a S = v
  have hM : (∑ S ∈ M, I S) = ∑ u ∈ M.biUnion P, weight v u := by
    have hDM : (M : Set (Block G)).PairwiseDisjoint P :=
      hDis.subset (fun S hS => (mem_filter.mp hS).1)
    rw [sum_biUnion hDM]
    apply sum_congr rfl
    intro S hS
    simp only [I,(mem_filter.mp hS).2]
  have hSub : M.biUnion P ⊆ G.neighborFinset v := by
    intro u hu
    obtain ⟨S,hS,huS⟩ := mem_biUnion.mp hu
    have he := (mem_filter.mp hS).2
    change blockAnchor G S = v at he
    have ha := blockAnchor_mem G S
    obtain ⟨hne,huS⟩ := mem_erase.mp huS
    exact (G.mem_neighborFinset _ _).mpr (S.property.clique (he ▸ ha) huS (he ▸ hne).symm)
  change (∑ S ∈ M, I S) ≤ 2+2*slack v
  rw [hM]
  calc
    _ ≤ bankDegree G weight v := sum_le_sum_of_subset_of_nonneg hSub (fun u hu _ => hWeight v u ((G.mem_neighborFinset _ _).mp hu))
    _ ≤ _ := by
      by_cases hv : (G.neighborFinset v).Nonempty
      · rw [hDegree v hv]
        linarith only [hDeficit v]
      · rw [bankDegree,not_nonempty_iff_eq_empty.mp hv,sum_empty]
        linarith only [hSlack v]

end WeightedECSS.Bank
