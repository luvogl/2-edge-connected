module

public import Solution.Banks.BlockMasks
public import Solution.Banks.ResidualPaths
import Mathlib.Tactic

/-! Express the path pruning rule with the edge and vertex masks available to the machine. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

open Bank
variable (G : Graph)

@[expose] def bankIncidences (A : Edges G) (v : V G) : Edges G :=
  (G.blockOwnerLabels A).filter fun e => v ∈ G.bankBlockMask A e

@[expose] def articulationMask (A : Edges G) : Shore G :=
  univ.filter fun v => 2 ≤ (G.bankIncidences A v).card

@[expose] def branchMask (A : Edges G) : Shore G :=
  univ.filter fun v => 3 ≤ (G.bankIncidences A v).card

variable {G}

private theorem articulation_iff_mask (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) (v : V G) :
    v ∈ G.articulationMask A ↔ Articulation (G.simpleMask A) v := by
  let E := G.bankBlockOwnersEquiv A hShort hLoop
  change _ ↔ _
  simp only [articulationMask,mem_filter,mem_univ,true_and]
  change 1 < (G.bankIncidences A v).card ↔ _
  rw [one_lt_card_iff]
  constructor
  · rintro ⟨e,f,he,hf,hne⟩
    obtain ⟨heO,heV⟩ := mem_filter.mp he
    obtain ⟨hfO,hfV⟩ := mem_filter.mp hf
    exact ⟨E ⟨e,heO⟩,E ⟨f,hfO⟩,fun h => hne (congrArg Subtype.val (E.injective h)),heV,hfV⟩
  · rintro ⟨S,T,hne,hS,hT⟩
    obtain ⟨e,he⟩ := E.surjective S
    obtain ⟨f,hf⟩ := E.surjective T
    have hu : v ∈ (E e).val := he.symm ▸ hS
    have hv : v ∈ (E f).val := hf.symm ▸ hT
    exact ⟨e.val,f.val,mem_filter.mpr ⟨e.property,hu⟩,mem_filter.mpr ⟨f.property,hv⟩,
      fun h => hne (he.symm.trans ((congrArg E (Subtype.ext h)).trans hf))⟩

private theorem spine_degree_eq_incidence_card (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) (v : V G)
    (hv : Articulation (G.simpleMask A) v) :
    (blockSpine (G.simpleMask A)).degree (Sum.inl v) = (G.bankIncidences A v).card := by
  let E := G.bankBlockOwnersEquiv A hShort hLoop
  let S := (blockSpine (G.simpleMask A)).neighborFinset (Sum.inl v)
  let f (e : ↥(G.bankIncidences A v)) : ↥S :=
    ⟨Sum.inr (E ⟨e.val,(mem_filter.mp e.property).1⟩),
      ((blockSpine (G.simpleMask A)).mem_neighborFinset _ _).mpr ⟨(mem_filter.mp e.property).2,hv⟩⟩
  have hf : Function.Injective f := by
    intro e g h
    have he := E.injective (Sum.inr.inj (congrArg Subtype.val h))
    exact Subtype.ext (congrArg (fun x : ↥(G.blockOwnerLabels A) => x.val) he)
  have hSur : Function.Surjective f := by
    rintro ⟨z,hz⟩
    have hZ := ((blockSpine (G.simpleMask A)).mem_neighborFinset _ _).mp hz
    cases z with
    | inl z => exact hZ.elim
    | inr z =>
      obtain ⟨e,he⟩ := E.surjective z
      have hh : v ∈ (E e).val := he.symm ▸ hZ.1
      refine ⟨⟨e.val,mem_filter.mpr ⟨e.property,hh⟩⟩,?_⟩
      exact Subtype.ext (congrArg Sum.inr he)
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hf,hSur⟩)
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact ((blockSpine (G.simpleMask A)).card_neighborFinset_eq_degree _).symm.trans hc.symm

private theorem spine_branch_iff_mask (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) (v : V G) :
    v ∈ G.branchMask A ↔ 3 ≤ (blockSpine (G.simpleMask A)).degree (Sum.inl v) := by
  by_cases hv : Articulation (G.simpleMask A) v
  · simp only [branchMask,mem_filter,mem_univ,true_and,spine_degree_eq_incidence_card A hShort hLoop v hv]
  · have hArt := (articulation_iff_mask A hShort hLoop v).not.mpr hv
    have hn : ¬ 2 ≤ (G.bankIncidences A v).card := fun h =>
      hArt (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp only [blockSpine_degree_of_private _ hv,branchMask,mem_filter,mem_univ,true_and]
    omega

variable (G)

@[expose] def keptBlockLabel (A : Edges G) (e : E G) : Prop :=
  (G.bankBlockMask A e ∩ G.articulationMask A).card = 2 ∧ Disjoint (G.bankBlockMask A e) (G.branchMask A)

@[expose] def openedBlockLabel (A : Edges G) (e : E G) : Prop :=
  (G.bankBlockMask A e).card = 2 ∨ (G.ends e).1 ∉ G.articulationMask A ∨ (G.ends e).2 ∉ G.articulationMask A

@[expose] def prunedBanks (A : Edges G) : Edges G :=
  A.filter fun e => G.keptBlockLabel A e ∧ G.openedBlockLabel A e

@[expose] def retainedBankMask (A : Edges G) : Edges G :=
  A.filter (G.keptBlockLabel A)

theorem kept_block_iff (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2)
    {e : E G} (he : e ∈ A) {S : Block (G.simpleMask A)} (hEq : G.bankBlockMask A e = S.val) :
    G.keptBlockLabel A e ↔ S ∉ removedBlocks (G.simpleMask A) := by
  have hArt : S.val ∩ G.articulationMask A = S.val.filter (Articulation (G.simpleMask A)) := by
    ext v
    simp only [mem_inter,mem_filter,articulation_iff_mask A hShort hLoop]
  simp only [keptBlockLabel,hEq,hArt,← blockSpine_right_degree,removedBlocks,mem_filter,mem_univ,true_and,
    not_or,not_not,disjoint_left,spine_branch_iff_mask A hShort hLoop]
  constructor
  · rintro ⟨hSize,hDis⟩
    refine ⟨hSize,?_⟩
    rintro ⟨v,hv,hB⟩
    exact hDis hv.1 hB
  · rintro ⟨hSize,hDis⟩
    refine ⟨hSize,fun v hv hB => ?_⟩
    have hA : Articulation (G.simpleMask A) v := by
      by_contra hn
      have h := blockSpine_degree_of_private _ hn
      omega
    exact hDis ⟨v,⟨hv,hA⟩,hB⟩

private theorem open_block_iff (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) {e : E G} {u v : V G}
    {S : Block (G.simpleMask A)} (hEq : G.bankBlockMask A e = S.val) (hEnds : G.unorderedEnds e = s(u,v)) :
    G.openedBlockLabel A e ↔ S.val.card = 2 ∨ ¬ Articulation (G.simpleMask A) u ∨ ¬ Articulation (G.simpleMask A) v := by
  rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
    simp only [openedBlockLabel,hEq,h0,h1,articulation_iff_mask A hShort hLoop]
  tauto

theorem simpleMask_prunedBanks (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    G.simpleMask (G.prunedBanks A) = retainedPaths (G.simpleMask A) := by
  ext u v
  constructor
  · rintro ⟨hne,e,he,h⟩
    obtain ⟨heA,hKeep,hOpen⟩ := mem_filter.mp he
    let B : Block (G.simpleMask A) := ⟨G.bankBlockMask A e,G.isBankBlockMask A hShort heA (hLoop e heA)⟩
    have hends := G.bankBlockMask_ends A e
    have hUV : u ∈ B.val ∧ v ∈ B.val := by
      rcases (G.simpleMask_ends_iff _ _ _).mp h with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · exact ⟨h0 ▸ hends.1,h1 ▸ hends.2⟩
      · exact ⟨h1 ▸ hends.2,h0 ▸ hends.1⟩
    exact ⟨⟨hne,e,heA,h⟩,B,(G.kept_block_iff A hShort hLoop heA rfl).mp hKeep,hUV.1,hUV.2,
      (G.open_block_iff A hShort hLoop rfl h).mp hOpen⟩
  · rintro ⟨⟨hne,e,he,h⟩,B,hB,hu,hv,hOpen⟩
    have hEq : G.bankBlockMask A e = B.val := by
      apply G.bankBlockMask_eq A hShort (hLoop e he) B.property
      · rcases (G.simpleMask_ends_iff _ _ _).mp h with ⟨h0,_⟩ | ⟨h0,_⟩
        · exact h0.symm ▸ hu
        · exact h0.symm ▸ hv
      · rcases (G.simpleMask_ends_iff _ _ _).mp h with ⟨_,h1⟩ | ⟨_,h1⟩
        · exact h1.symm ▸ hv
        · exact h1.symm ▸ hu
    exact ⟨hne,e,mem_filter.mpr ⟨he,(G.kept_block_iff A hShort hLoop he hEq).mpr hB,
      (G.open_block_iff A hShort hLoop hEq h).mpr hOpen⟩,h⟩

end WeightedECSS.Graph
