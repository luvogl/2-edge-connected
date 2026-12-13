module

public import Solution.Graph.ComponentEncoding
public import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Machines.Composition
import Solution.Machines.GraphHeader
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Represent an old component by its least vertex while keeping the physical edge indices. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

def Machine.minimumMaskIndex : Machine :=
  (Machine.mapWord (fun bit => [!bit]) []).compose Machine.takeUnaryPrefix

theorem Machine.runs_minimumMaskIndex {n : ℕ} (S : Finset (Fin n)) (h : S.Nonempty) :
    Machine.minimumMaskIndex.runs (setWord S) (List.replicate (S.min' h).val true) := by
  let i := S.min' h
  let bits := (setWord S).map (!·)
  have he : bits = List.replicate i.val true ++ false :: bits.drop (i.val+1) := by
    have hh : i.val < bits.length := by simpa only [bits,List.length_map,setWord,List.length_ofFn] using i.isLt
    have hFront : bits.take i.val = List.replicate i.val true := by
      apply List.ext_getElem
      · simp only [List.length_take,List.length_replicate,min_eq_left hh.le]
      · intro j hj hj'
        have hji : j < i.val := by simpa only [List.length_replicate] using hj'
        have hno : ⟨j,hji.trans i.isLt⟩ ∉ S := fun hs =>
          (Nat.not_le_of_lt hji) (S.min'_le _ hs)
        simp only [bits,List.getElem_take,List.getElem_map,setWord,List.getElem_ofFn,hno,decide_false,
          Bool.not_false,List.getElem_replicate]
    have hAt : bits[i.val] = false := by
      have hi : i ∈ S := S.min'_mem h
      simp only [bits,List.getElem_map,setWord,List.getElem_ofFn,Fin.eta,hi,decide_true,Bool.not_true]
    calc
      bits = bits.take i.val ++ bits.drop i.val := (List.take_append_drop _ _).symm
      _ = _ := by rw [hFront,List.drop_eq_getElem_cons hh,hAt]
  have hInv := Machine.runs_mapWord (fun bit => [!bit]) [] (setWord S)
  simp only [List.append_nil,← List.map_eq_flatMap] at hInv
  change (Machine.mapWord (fun bit => [!bit]) []).runs (setWord S) bits at hInv
  have hp := Machine.runs_takeUnaryPrefix i.val (bits.drop (i.val+1))
  rw [← he] at hp
  exact Machine.runs_compose _ _ _ _ _ hInv hp

namespace Graph

variable (G : Graph)

theorem component_nonempty_at (F : Edges G) (v : V G) : (G.component F v).Nonempty :=
  ⟨v,(G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)⟩

@[expose] def componentRoot (F : Edges G) (v : V G) : V G :=
  (G.component F v).min' (G.component_nonempty_at F v)

theorem componentRoot_mem (F : Edges G) (v : V G) : G.componentRoot F v ∈ G.component F v :=
  min'_mem _ _

theorem componentRoot_eq_iff (F : Edges G) (u v : V G) :
    G.componentRoot F u = G.componentRoot F v ↔ G.joined F u v := by
  constructor
  · intro h
    have hu := (G.mem_component_iff _ _ _).mp (G.componentRoot_mem F u)
    have hv := (G.mem_component_iff _ _ _).mp (G.componentRoot_mem F v)
    exact G.joined_trans (h ▸ hu) (G.joined_symm hv)
  · intro h
    have hh := (G.component_eq_iff _ _ _).mpr h
    simp only [componentRoot,hh]

@[reducible, expose] def componentGraph (F : Edges G) : Graph where
  n := G.n
  m := G.m
  ends e := (G.componentRoot F (G.ends e).1,G.componentRoot F (G.ends e).2)
  c _ := 0
  nonneg _ := le_rfl

theorem componentGraph_cut (F A : Edges G) (S : Shore (G.componentGraph F)) :
    (G.componentGraph F).cut A S = G.cut A (univ.filter fun v => G.componentRoot F v ∈ S) := by
  ext e
  simp only [Graph.mem_cut_iff,componentGraph,mem_filter,mem_univ,true_and]

end Graph

end WeightedECSS
