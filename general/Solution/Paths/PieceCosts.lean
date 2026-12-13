module

public import Solution.Paths.PieceGuarantees
public import Solution.Paths.BetweenPurchase
import Solution.Paths.ChainBudget
import Solution.Ascending.SmallDeferralBudget
import Solution.Graph.Connectivity
import Solution.Parameters
import Mathlib.Tactic

/-! Charge the selected nonterminal intervals and sum the budgets for all working pieces. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem pieceNonterminal_mass {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    (x : Point G) (hx : ∀ e ∈ X, 0 ≤ x e) :
    (∑ C ∈ G.usedOpenPieces (F \ R) J, G.mass x (G.pieceNonterminal F (F \ R) J X C)) ≤ G.nonterminalMass F X U x := by
  let I := G.usedOpenPieces (F \ R) J
  let D := G.pieceNonterminal F (F \ R) J X
  let W := (U.biUnion id).filter fun v => 2 ≤ G.degree F v
  have hIX : ∀ C, D C ⊆ G.internal X C := fun _ => (filter_subset _ _).trans (filter_subset _ _)
  have hdis : (I : Set (Shore G)).PairwiseDisjoint D := by
    intro C hc B hb hne
    have hc' := (mem_filter.mp (mem_filter.mp hc).1).1
    have hb' := (mem_filter.mp (mem_filter.mp hb).1).1
    have hd := G.components_disjoint ((F \ R) ∪ J) C hc' B hb' hne
    exact disjoint_left.mpr fun e he hf => disjoint_left.mp hd (mem_filter.mp (hIX C he)).2.1 (mem_filter.mp (hIX B hf)).2.1
  have hsub : I.biUnion D ⊆ W.biUnion (fun v => G.cut X {v}) := by
    intro e he
    obtain ⟨C,hC,heD⟩ := mem_biUnion.mp he
    obtain ⟨heX,ha,hb⟩ := mem_filter.mp (hIX C heD)
    have hC' := (mem_filter.mp (mem_filter.mp hC).1).1
    have hU := G.used_piece_region h hC' (mem_filter.mp hC).2
    have hne : (G.ends e).1 ≠ (G.ends e).2 := fun hEq => h.2.1 e heX (hEq ▸ G.joined_refl _ _)
    have hn := (mem_filter.mp heD).2
    change ¬ (G.degree F (G.ends e).1 ≤ 1 ∧ G.degree F (G.ends e).2 ≤ 1) at hn
    by_cases hda : 2 ≤ G.degree F (G.ends e).1
    · refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hU ha,hda⟩,(G.mem_cut_iff _ _ _).mpr ⟨heX,?_⟩⟩
      simp [hne.symm]
    · have hdb : 2 ≤ G.degree F (G.ends e).2 := by omega
      refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hU hb,hdb⟩,(G.mem_cut_iff _ _ _).mpr ⟨heX,?_⟩⟩
      simp [hne]
  let w (e : E G) := max 0 (x e)
  have hw : ∀ e ∈ X, w e = x e := fun e he => max_eq_right (hx e he)
  have hmass (A : Edges G) (hA : A ⊆ X) : G.mass w A = G.mass x A :=
    sum_congr rfl fun e he => hw e (hA he)
  change (∑ C ∈ I, G.mass x (D C)) ≤ ∑ v ∈ W, G.mass x (G.cut X {v})
  calc
    _ = G.mass x (I.biUnion D) := (sum_biUnion hdis).symm
    _ ≤ G.mass x (W.biUnion (fun v => G.cut X {v})) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => by
        obtain ⟨v,_,he⟩ := mem_biUnion.mp he
        exact hx e ((G.mem_cut_iff _ _ _).mp he).1)
    _ = G.mass w (W.biUnion (fun v => G.cut X {v})) := (hmass _ (fun e he => by
        obtain ⟨v,_,he⟩ := mem_biUnion.mp he
        exact ((G.mem_cut_iff _ _ _).mp he).1)).symm
    _ ≤ ∑ v ∈ W, G.mass w (G.cut X {v}) := G.mass_biUnion_le (fun _ => le_max_left _ _) W _
    _ = _ := sum_congr rfl fun v _ => hmass _ (fun e he => ((G.mem_cut_iff _ _ _).mp he).1)

set_option maxHeartbeats 650000 in
theorem working_purchases_budget {F X R J : Edges G} {U : Finset (Shore G)} {g : Guide G}
    (h : G.provisional F X R J U) (hy : ∀ e ∈ X, 0 ≤ realPoint g e) (H A B : Shore G → Edges G)
    (hp : ∀ C ∈ G.usedOpenPieces (F \ R) J, PieceGuarantees G g F (F \ R) J X C (H C) (A C) (B C)) :
    let k := (G.components F).card
    let p := (G.openPieces (F \ R) J).card
    let v₂ := G.twoCycleCount (F \ R) J
    let Q := G.nonterminalMass F X U (realPoint g)
    let I := G.usedOpenPieces (F \ R) J
    let W := G.betweenPurchase (F \ R) J X
    (W ∪ I.biUnion H).card ≤ 2*k + 14*p ∧
    (((W ∪ I.biUnion A) ∪ I.biUnion B).card : ℝ) ≤ 2*k - ((k : ℝ) - v₂)/10 + 15*p + Q/tinyT := by
  let P := F \ R
  let I := G.usedOpenPieces P J
  let Z := G.closedPieces P J
  let W := G.betweenPurchase P J X
  let p := (G.openPieces P J).card
  let o := ∑ C ∈ I, (G.pieceChildren F C).card
  let q := ∑ C ∈ Z.filter (fun C => (G.internal J C).card ≠ 2), (G.internal J C).card
  let v₂ := G.twoCycleCount P J
  let k := (G.components F).card
  let Q := G.nonterminalMass F X U (realPoint g)
  have ho : (o : ℝ) = ∑ C ∈ I, ((G.pieceChildren F C).card : ℝ) := by simp only [o,Nat.cast_sum]
  have hD := h.2.2.2.2.2.2.2
  have hloop : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2 := fun _ he => G.provisional_loopless h he
  have hw := G.betweenPurchase_card (X := X) hD hloop
  have hW : (W.card : ℝ) ≤ (∑ C ∈ Z, ((G.internal J C).card + 2 : ℝ)) + 4*p := by
    exact_mod_cast hw
  have hZ := cycleSize_budget Z (fun C => (G.internal J C).card) (fun C hC => (G.closed_piece_connector_count h hC).1)
  have hz : (W.card : ℝ) ≤ 2*v₂+(5/3 : ℝ)*q+4*p := by
    change (∑ C ∈ Z, ((G.internal J C).card + 2 : ℝ)) ≤ 2*v₂+(5/3 : ℝ)*q at hZ
    linarith only [hW,hZ]
  have hi : (I.card : ℝ) ≤ p := by exact_mod_cast card_le_card (filter_subset _ _ : I ⊆ G.openPieces P J)
  have hNat (D : Shore G → Edges G) : ((I.biUnion D).card : ℝ) ≤ ∑ C ∈ I, ((D C).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (I.biUnion D).card ≤ ∑ C ∈ I, (D C).card)
  have hH : ((I.biUnion H).card : ℝ) ≤ 2*o := by
    apply (hNat H).trans
    rw [ho]
    rw [mul_sum]
    apply sum_le_sum
    intro C hc
    exact_mod_cast (hp C hc).ordinary_bound.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
  have hA : ((I.biUnion A).card : ℝ) ≤ (19/10 : ℝ)*o + 8*p := by
    refine (hNat A).trans ?_
    have hA' : ∑ C ∈ I, ((A C).card : ℝ) ≤
        ∑ C ∈ I, ((19/10 : ℝ)*(G.pieceChildren F C).card + 8) :=
      sum_le_sum fun C hc => by have h := (hp C hc).saving_bound; linarith only [h]
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hA'
    rw [ho]
    linarith only [hA',hi]
  have ht : 0 < (tinyT : ℝ) := by exact_mod_cast tinyT_pos
  have hB : ((I.biUnion B).card : ℝ) ≤ Q/tinyT := by
    refine (hNat B).trans ?_
    calc
      _ ≤ ∑ C ∈ I, G.mass (realPoint g) (G.pieceNonterminal F P J X C)/tinyT :=
        sum_le_sum fun C hc => (hp C hc).heavy_bound
      _ = (∑ C ∈ I, G.mass (realPoint g) (G.pieceNonterminal F P J X C))/tinyT := (sum_div _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (G.pieceNonterminal_mass h (realPoint g) hy) ht.le
  have hu (D E : Edges G) : ((D ∪ E).card : ℝ) ≤ D.card + E.card := by exact_mod_cast card_union_le D E
  have hpo : ((W ∪ I.biUnion H).card : ℝ) ≤ 2*o+(5/3 : ℝ)*q+2*v₂+6*p := by
    have h := hu W (I.biUnion H)
    have hp : (0 : ℝ) ≤ p := by positivity
    linarith only [h,hz,hH,hp]
  have hps : (((W ∪ I.biUnion A) ∪ I.biUnion B).card : ℝ) ≤ (19/10 : ℝ)*o+(5/3 : ℝ)*q+2*v₂+14*p+Q/tinyT := by
    have h := hu W (I.biUnion A)
    have h' := hu (W ∪ I.biUnion A) (I.biUnion B)
    have hp : (0 : ℝ) ≤ p := by positivity
    linarith only [h,h',hz,hA,hB,hp]
  obtain ⟨hkp,hk⟩ := G.piece_accounting h
  obtain ⟨hh,ha⟩ := paths_cost_sum k p o q v₂ Q _ _ hkp hk hpo hps
  exact ⟨by exact_mod_cast hh,ha⟩

end WeightedECSS.Graph
