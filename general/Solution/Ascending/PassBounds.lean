module

public import Solution.Ascending.BandAdvance
import all Solution.Terminal.WireBounds
import Solution.Ascending.GridEncodingBounds
import Mathlib.Tactic

/-! A polynomial budget for the carried trace and any violated row retained
by the band loop. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

def passPadding : Polynomial ℕ := 3 * terminalWireBound + 2

theorem PrefixInput.payload_bound (d : PrefixInput) :
    (true :: d.payload).length ≤ passPadding.eval (graphWord d.x.G).length := by
  let G := d.x.G
  let L := (graphWord G).length
  let N := historyBase*(L+1)
  let cap := 2*N+1+(2*N+1+N*bandWidth N)+entryWidth N
  have hL : L ≤ N := (Nat.le_succ L).trans (by
    simpa only [one_mul] using Nat.mul_le_mul_right (L+1)
      (show 1 ≤ historyBase by unfold historyBase; omega))
  have hN : d.x.p.count ≤ N := by
    have h := G.grid_count_le_length d.x.valid.2.1 d.x.valid.2.2
    let k := (10^40 : ℕ)
    have he : 1 + k*(2*L+1) ≤ (2*k+1)*(L+1) := by
      calc
        _ = (2*k)*L+(k+1) := by ring
        _ ≤ (2*k+1)*L+(2*k+1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
        _ = _ := by ring
    exact h.trans (he.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  have hi := d.bound.trans hN
  have hBase : periodB ≤ historyBase := Nat.le_add_right _ _
  have hBaseN : historyBase ≤ N := by
    change historyBase ≤ historyBase*(L+1)
    simpa only [mul_one] using Nat.mul_le_mul_left historyBase (show 1 ≤ L+1 by omega)
  have hr : d.t.residue ≤ N := d.hist.1.le.trans (hBase.trans hBaseN)
  have hSave (k : ℕ) (_ : k ≤ d.i) : d.t.saving k ⊆ d.x.climb.parts (k+1) := by
    rw [d.saving_eq]
    exact filter_subset _ _
  have ht := d.x.climb.trace_bound_of_history d.hist hSave N (G.graph_vertices_le_length.trans hL)
    (G.graph_labels_le_length.trans hL) hi hr
  have hEval : terminalWireBound.eval L =
      cap + (N+2*N+1+N*terminalEntryWidth N) + (2*N+1+N*N) + N := by
    simp only [terminalWireBound,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat,
      cap,entryWidth,bandWidth,terminalEntryWidth,penaltyWidth,N]
  change (true :: d.payload).length ≤ passPadding.eval L
  rw [passPadding,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_ofNat,hEval]
  simp only [PrefixInput.payload,List.length_cons,frameWord_length,List.length_replicate]
  change (d.x.climb.traceWord d.t d.i).length ≤ cap at ht
  omega

theorem violation_bound {G : Graph} {d : Guide G} {p : Grid} {T : Terminal G} {x : Point G} {w : Word}
    (hT : G.hist d p T) (hV : G.violates T x w) :
    (false :: w).length ≤ passPadding.eval (graphWord G).length := by
  obtain ⟨y,t,i,C,hReady,_,hTerminal⟩ := hT
  let a : Climb G := ⟨d,p,y⟩
  have hbound := (a.ready_wire_lengths hReady).2 C T hTerminal
  have hTerm : (G.terminalWord T).length ≤ terminalWireBound.eval (graphWord G).length := by
    have h := hbound.1
    simp only [List.length_append] at h
    omega
  have hn := G.graph_vertices_le_length
  have hEval : (graphWord G).length ≤ terminalWireBound.eval (graphWord G).length := by
    let L := (graphWord G).length
    let N := historyBase*(L+1)
    have hL : L ≤ N := (Nat.le_succ L).trans (by
      simpa only [one_mul] using Nat.mul_le_mul_right (L+1)
        (show 1 ≤ historyBase by unfold historyBase; omega))
    have he : N ≤ terminalWireBound.eval L := by
      unfold terminalWireBound
      rw [Polynomial.eval_add]
      have hN : (Polynomial.C historyBase * (Polynomial.X + 1)).eval L = N := by
        simp only [Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,N]
      rw [hN]
      omega
    exact hL.trans he
  rw [passPadding,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_ofNat]
  rcases hV with ⟨v,hv,hd,rfl⟩ | ⟨u,rfl,U,J,hI,hR,rfl⟩
  · simp only [List.length_cons,List.length_append,setWord,List.length_ofFn]
    omega
  · have hRow := hbound.2 U J hI
    simp only [List.length_cons,List.length_append] at hRow ⊢
    omega

end WeightedECSS
