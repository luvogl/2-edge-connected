module

public import Solution.Graph.ScaledRelabeling
public import Solution.Normalization.CanonicalReduction
import Solution.Normalization.BankTies
import Mathlib.Data.Fintype.EquivFin

/-! Valid normalizations differ only by labels and a positive price scale. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

namespace Reduction

private lemma vertex_labels {G M N : Graph} (R : Reduction G M) (S : Reduction G N)
    (hR : R.valid G) (hS : S.valid G) : ∃ v : V M ≃ V N, ∀ u, v (R.vertex u) = S.vertex u := by
  classical
  choose back hBack using hR.1
  let f (v : V M) := S.vertex (back v)
  have hEq (u : V G) : f (R.vertex u) = S.vertex u :=
    (hS.2.2.2.1 _ _).mpr ((hR.2.2.2.1 _ _).mp (hBack _))
  have hi : Function.Injective f := by
    intro u v h
    have hh := (hR.2.2.2.1 (back u) (back v)).mpr ((hS.2.2.2.1 _ _).mp h)
    exact (hBack u).symm.trans (hh.trans (hBack v))
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨u,rfl⟩ := hS.1 v
    exact ⟨R.vertex u,hEq u⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hEq⟩

private def indexedBank {M : Graph} {α : Type} [LinearOrder α] (v : V M → α) (q : α × α) : Edges M :=
  univ.filter fun e => bankKey (v (M.ends e).1,v (M.ends e).2) = q

private lemma indexBank_cap {M : Graph} {α : Type} [LinearOrder α] (K : ℚ) (hN : M.normal K)
    (v : V M → α) (hi : Function.Injective v) (q : α × α) : (indexedBank v q).card ≤ 2 := by
  rcases (indexedBank v q).eq_empty_or_nonempty with h | ⟨e,he⟩
  · simp [h]
  · have heq := (mem_filter.mp he).2
    have hSub : indexedBank v q ⊆ M.bank (M.ends e).1 (M.ends e).2 := by
      intro f hf
      have h := (bankKey_eq_iff _ _).mp ((mem_filter.mp hf).2.trans heq.symm)
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases h with h | h
      · exact Or.inl (Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h)))
      · exact Or.inr (Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h)))
    exact (card_le_card hSub).trans (hN.2.2.1 _ _)

private def originalBank (G : Graph) {α : Type} [LinearOrder α] (v : V G → α) (q : α × α) : Edges G :=
  univ.filter fun e => bankKey (v (G.ends e).1,v (G.ends e).2) = q ∧ v (G.ends e).1 ≠ v (G.ends e).2

private lemma banks_select {G M : Graph} {α : Type} [LinearOrder α]
    (R : Reduction G M) (hR : R.valid G) (K : ℚ) (hN : M.normal K)
    (v : V M → α) (hv : Function.Injective v) (q : α × α) :
    isBankSelection (originalBank G (v ∘ R.vertex) q) ((indexedBank v q).image R.edge) G.c := by
  classical
  let I := indexedBank v q
  let A := originalBank G (v ∘ R.vertex) q
  have hEq (i : E M) : bankKey (v (M.ends i).1,v (M.ends i).2) =
      bankKey (v (R.vertex (G.ends (R.edge i)).1),v (R.vertex (G.ends (R.edge i)).2)) := by
    rw [(hR.2.2.2.2.1 i).1]
  have hSub : I.image R.edge ⊆ A := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have h := (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,hEq i ▸ h,?_⟩
    intro heq
    apply (hR.2.2.2.2.1 i).2.1
    rw [(hR.2.2.2.2.1 i).1]
    exact hv heq
  have hCard : (I.image R.edge).card = I.card := card_image_of_injective _ hR.2.1
  have hCap : I.card ≤ 2 := indexBank_cap K hN v hv q
  refine ⟨hSub,hCard.trans_le hCap,?_⟩
  intro e he
  have ⟨heA,hNot⟩ := mem_sdiff.mp he
  have hBank := (mem_filter.mp heA).2
  have hNe : R.vertex (G.ends e).1 ≠ R.vertex (G.ends e).2 := fun h => hBank.2 (congrArg v h)
  have hGlobal : e ∉ univ.image R.edge := by
    rintro he'
    obtain ⟨i,_,rfl⟩ := mem_image.mp he'
    have hi : i ∈ I := mem_filter.mpr ⟨mem_univ _,(hEq i).trans hBank.1⟩
    exact hNot (mem_image_of_mem _ hi)
  obtain ⟨i,j,hij,hi,hj,hci,hcj⟩ := hR.2.2.2.2.2 e hNe hGlobal
  have hI {i : E M} (hi : i ∈ M.bank (R.vertex (G.ends e).1) (R.vertex (G.ends e).2)) : i ∈ I := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp hi).2 with h | h
    · simpa only [h,Function.comp_apply] using hBank.1
    · have hs := (bankKey_eq_iff (v (R.vertex (G.ends e).2),v (R.vertex (G.ends e).1))
        (v (R.vertex (G.ends e).1),v (R.vertex (G.ends e).2))).mpr (Or.inr rfl)
      rw [h]
      exact hs.trans hBank.1
  have hPair : ({i,j} : Edges M) ⊆ I := insert_subset (hI hi) (singleton_subset_iff.mpr (hI hj))
  have hTwo : ({i,j} : Edges M).card = 2 := card_pair hij
  have hFull : I.card = 2 := le_antisymm hCap (hTwo ▸ card_le_card hPair)
  have hIEq : ({i,j} : Edges M) = I := eq_of_subset_of_card_le hPair (hFull ▸ hTwo.ge)
  refine ⟨hCard.trans hFull,?_⟩
  intro f hf
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hf
  change k ∈ I at hk
  rw [← hIEq,mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hci
  · exact hcj

private def key {G M : Graph} {α : Type} [LinearOrder α] (R : Reduction G M) (v : V M → α) (i : E M) :=
  (bankKey (v (M.ends i).1,v (M.ends i).2),G.c (R.edge i))

private lemma key_count {G M : Graph} {α : Type} [LinearOrder α] (R : Reduction G M) (hR : R.valid G)
    (v : V M → α) (q : α × α) (c : ℚ) :
    Fintype.card {i : E M // key R v i = (q,c)} =
      (((indexedBank v q).image R.edge).filter fun e => G.c e = c).card := by
  classical
  let I := indexedBank v q
  let F := (univ : Edges M).filter fun i => key R v i = (q,c)
  have hCard : Fintype.card {i : E M // key R v i = (q,c)} = F.card := by
    let e : {i : E M // key R v i = (q,c)} ≃ (F : Type) := Equiv.subtypeEquivRight fun i => by
      simp only [F,mem_filter,mem_univ,true_and]
    exact (Fintype.card_congr e).trans (Fintype.card_coe F)
  have hEq : F.image R.edge = ((I.image R.edge).filter fun e => G.c e = c) := by
    ext e
    simp only [mem_image,F,mem_filter,mem_univ,true_and,key,Prod.mk.injEq,I,indexedBank]
    constructor
    · rintro ⟨i,⟨hi,hc⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hc⟩
    · rintro ⟨⟨i,hi,rfl⟩,hc⟩
      exact ⟨i,⟨hi,hc⟩,rfl⟩
  rw [hCard,← hEq,card_image_of_injective _ hR.2.1]

theorem scaledRelabeling_exists {G M N : Graph} (R : Reduction G M) (S : Reduction G N)
    (hR : R.valid G) (hS : S.valid G) (K : ℚ) (hM : M.normal K) (hN : N.normal K) :
    ∃ f : ScaledRelabeling M N, f.scale = S.scale/R.scale := by
  classical
  obtain ⟨v,hv⟩ := vertex_labels R S hR hS
  have hV : (v ∘ R.vertex) = S.vertex := funext hv
  have hEq (p : (V N × V N) × ℚ) :
      Fintype.card {i : E M // key R v i = p} = Fintype.card {j : E N // key S id j = p} := by
    rcases p with ⟨q,c⟩
    rw [key_count R hR,key_count S hS]
    have hA := banks_select R hR K hM v v.injective q
    have hB := banks_select S hS K hN id Function.injective_id q
    rw [hV] at hA
    exact bank_selection_price_card hA hB c
  let label := Equiv.ofFiberEquiv (fun (p : (V N × V N) × ℚ) => Fintype.equivOfCardEq (hEq p))
  have hKey (i : E M) : key S id (label i) = key R v i :=
    Equiv.ofFiberEquiv_map (fun p => Fintype.equivOfCardEq (hEq p)) i
  refine ⟨⟨v,label,S.scale/R.scale,div_pos hS.2.2.1 hR.2.2.1,?_,?_⟩,rfl⟩
  · intro i
    have ht := (bankKey_eq_iff _ _).mp (congrArg Prod.fst (hKey i))
    rcases ht with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro i
    have hc : G.c (S.edge (label i)) = G.c (R.edge i) := congrArg Prod.snd (hKey i)
    rw [(hS.2.2.2.2.1 _).2.2,(hR.2.2.2.2.1 _).2.2,hc]
    field_simp [hR.2.2.1.ne']

end Reduction
end BoundedWeights
