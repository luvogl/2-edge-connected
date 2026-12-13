module

public import Solution.Graph.RootedTreeEdges
public import Solution.Graph.AncestorPaths
public import Solution.Graph.RootedSegments
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Ancestry and branches of the spanning tree used to augment a quotient. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

structure RootOrder (α : Type) where
  root : α
  before : α → α → Prop
  depth : α → ℕ
  parent : α → α
  meet : α → α → α
  refl : ∀ a, before a a
  trans : ∀ {a b c}, before a b → before b c → before a c
  antisymm : ∀ {a b}, before a b → before b a → a = b
  initial : ∀ a, before root a
  chain : ∀ {a b c}, before a c → before b c → before a b ∨ before b a
  strict : ∀ {a b}, before a b → a ≠ b → depth a < depth b
  parent_of : ∀ {a}, a ≠ root → before (parent a) a ∧ depth (parent a) + 1 = depth a
  meet_of : ∀ a b v, before v (meet a b) ↔ before v a ∧ before v b

namespace RootOrder

variable {α : Type} (T : RootOrder α)

lemma depth_mono {a b : α} (h : T.before a b) : T.depth a ≤ T.depth b := by
  by_cases e : a = b
  · rw [e]
  · exact (T.strict h e).le

lemma eq_of_depth {a b c : α} (ha : T.before a c) (hb : T.before b c)
    (h : T.depth a = T.depth b) : a = b := by
  by_contra he
  rcases T.chain ha hb with hab | hba
  · exact (T.strict hab he).ne h
  · exact (T.strict hba (Ne.symm he)).ne h.symm

lemma parent_between {a b : α} (hab : T.before a b) (hne : a ≠ b) : T.before a (T.parent b) := by
  have hb : b ≠ T.root := fun h => hne (T.antisymm (h ▸ hab) (h ▸ T.initial a))
  obtain ⟨hp,hd⟩ := T.parent_of hb
  rcases T.chain hab hp with h | h
  · exact h
  · have hs := T.strict hab hne
    have hl := T.depth_mono h
    have ha := T.eq_of_depth hab hp (by omega)
    exact ha ▸ T.refl a

lemma meet_left (a b : α) : T.before (T.meet a b) a :=
  ((T.meet_of a b _).mp (T.refl _)).1

lemma meet_right (a b : α) : T.before (T.meet a b) b :=
  ((T.meet_of a b _).mp (T.refl _)).2

variable [Fintype α] [DecidableEq α]

@[expose] def branchPool (a x : α) : Finset α :=
  univ.filter fun y => a ≠ y ∧ T.before a y ∧ T.before y x

lemma branch_nonempty {a x : α} (hax : T.before a x) (hne : a ≠ x) :
    (T.branchPool a x).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hne,hax,T.refl _⟩⟩

@[expose] def branch (a x : α) : α :=
  if h : (T.branchPool a x).Nonempty then
    Classical.choose (exists_min_image (T.branchPool a x) T.depth h)
  else x

lemma branch_spec {a x : α} (hax : T.before a x) (hne : a ≠ x) :
    T.before a (T.branch a x) ∧ T.before (T.branch a x) x ∧
      T.parent (T.branch a x) = a ∧ T.depth (T.branch a x) = T.depth a + 1 := by
  have he := T.branch_nonempty hax hne
  rw [branch,dite_eq_left he]
  let y := Classical.choose (exists_min_image (T.branchPool a x) T.depth he)
  obtain ⟨hy,hMin⟩ := Classical.choose_spec (exists_min_image (T.branchPool a x) T.depth he)
  change y ∈ T.branchPool a x at hy
  change T.before a y ∧ T.before y x ∧ T.parent y = a ∧ T.depth y = T.depth a + 1
  obtain ⟨hne',hay,hyx⟩ := (mem_filter.mp hy).2
  have hyroot : y ≠ T.root := fun h => hne' (T.antisymm (h ▸ hay) (h ▸ T.initial a))
  obtain ⟨hp,hd⟩ := T.parent_of hyroot
  have hap := T.parent_between hay hne'
  have heq : T.parent y = a := by
    by_contra! h
    have hMem : T.parent y ∈ T.branchPool a x :=
      mem_filter.mpr ⟨mem_univ _,Ne.symm h,hap,T.trans hp hyx⟩
    have hle := hMin _ hMem
    change T.depth y ≤ T.depth (T.parent y) at hle
    omega
  exact ⟨hay,hyx,heq,by rw [← heq,hd]⟩

lemma branch_eq_of_parent {a v x : α} (hv : v ≠ T.root) (hpar : T.parent v = a)
    (hvx : T.before v x) : T.branch a x = v := by
  obtain ⟨hParent,hDepth⟩ := T.parent_of hv
  rw [hpar] at hParent hDepth
  have hax := T.trans hParent hvx
  have hne : a ≠ x := fun h => by
    have h' := T.depth_mono hvx
    rw [← h] at h'
    omega
  obtain ⟨_,hbx,_,hbd⟩ := T.branch_spec hax hne
  exact T.eq_of_depth hbx hvx (by omega)

end RootOrder

open Graph

theorem root_edge_depth_strict {G : Graph} {A : Edges G} (hA : G.tree A) (r : V G)
    {u v : V G} (h : G.path A r u ⊆ G.path A r v) (hne : u ≠ v) :
    G.rootDepth A r u < G.rootDepth A r v := by
  apply card_lt_card
  exact (ssubset_iff_subset_ne).mpr ⟨h,fun he => hne (G.root_paths_injective hA r he)⟩

@[expose] def rootedOrder (G : Graph) (A : Edges G) (hA : G.tree A) (r : V G) : RootOrder (V G) where
  root := r
  before u v := G.path A r u ⊆ G.path A r v
  depth := G.rootDepth A r
  parent v := if h : r ≠ v then (G.rootEnds A r (Classical.choose (G.rootEnds_child_exists hA r v h))).1 else r
  meet u v := Classical.choose (G.common_root_path hA r u v)
  refl _ := Subset.rfl
  trans h g := h.trans g
  antisymm h g := G.root_paths_injective hA r (Subset.antisymm h g)
  initial _ := by simp [path,joined_refl]
  chain h g := G.rooted_paths_comparable hA _ _ _ _ h g
  strict h hn := root_edge_depth_strict hA r h hn
  parent_of := by
    intro v hv
    let e := Classical.choose (G.rootEnds_child_exists hA r v (Ne.symm hv))
    obtain ⟨he,hv'⟩ := Classical.choose_spec (G.rootEnds_child_exists hA r v (Ne.symm hv))
    obtain ⟨hp,_,hd,_⟩ := G.rootEnds_order hA r he
    simp only [dite_eq_left (Ne.symm hv)]
    rw [show (G.rootEnds A r e).2 = v from hv'] at hp hd
    exact ⟨hp.symm ▸ subset_insert _ _,hd⟩
  meet_of := by
    intro u v w
    rw [Classical.choose_spec (G.common_root_path hA r u v),subset_inter_iff]

end WeightedECSS.Frontier
