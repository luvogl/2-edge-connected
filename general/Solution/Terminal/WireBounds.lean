module

public import Solution.Terminal.PenaltyLengths
public import Solution.Ascending.GridEncodingBounds
import Solution.Machines.BinaryCanonical
import Solution.Exchanges.GraphicRank
import Mathlib.Tactic

/-! Bound the encodings of a ready prefix and of each terminal index
in terms of the original graph length. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

theorem natWord_length_le (k : ℕ) : (natWord k).length ≤ 2*k+1 := by
  have hn : k.size ≤ k := Nat.size_le.mpr k.lt_two_pow_self
  simp only [natWord,List.length_append,List.length_replicate,List.length_singleton,binary_digits_length]
  omega

theorem listWord_length_le {α : Type} (f : α → Word) (xs : List α) (B : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ B) :
    (listWord f xs).length ≤ 2*xs.length+1+xs.length*B := by
  have hxs : (xs.flatMap f).length ≤ xs.length * B := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := h a List.mem_cons_self
      have hb := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
      omega
  simpa only [listWord,List.length_append] using Nat.add_le_add (natWord_length_le _) hxs

theorem familyWord_length_le {n : ℕ} (S : Finset (Finset (Fin n))) :
    (familyWord S).length ≤ 2*S.card+1+S.card*n := by
  let ws := (S.val.map setWord).sort (· ≤ ·)
  have he : ws.length = S.card := by simp [ws,Multiset.length_sort]
  have h := listWord_length_le id ws n (fun w hw => by
    obtain ⟨A,hA,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hw)
    simp [setWord])
  rwa [he] at h

namespace Graph

variable (G : Graph)

theorem terminalBlocks_card_le {a : Climb G} {t : Trace G} {i : ℕ}
    {C : Shore G} {T : Terminal G} (hT : a.terminalAt t i C T) : T.blocks.card ≤ G.n := by
  have hsub : T.blocks ⊆ G.working a.x (t.entry i) (a.reserve i (t.entry i)) := by
    intro B hB
    rw [hT.1] at hB
    obtain ⟨v,hv,hBv⟩ := mem_biUnion.mp hB
    exact (mem_filter.mp (mem_filter.mp hBv).1).1
  exact (card_le_card hsub).trans (G.components_card_le_vertices _)

namespace Climb
variable {G : Graph} (a : Climb G)

theorem history_flags_subset {t : Trace G} {i : ℕ} (h : a.history t i) {k : ℕ} (hk : k ≤ i) :
    t.flags k ⊆ a.parts k := by
  cases k with
  | zero => rw [h.2.2.1]; exact empty_subset _
  | succ k =>
    have hh := h.2.2.2 k (by omega)
    rw [hh.2.2.2.2.2.2.2.1]
    exact filter_subset _ _

@[expose] def entryWidth (N : ℕ) : ℕ := 2*N + 2*(2*N+1+N*N)
@[expose] def bandWidth (N : ℕ) : ℕ := entryWidth N + 2*N+1+N*(N+2*N)

theorem trace_bound_of_history {t : Trace G} {i : ℕ} (h : a.history t i)
    (hSaving : ∀ k ≤ i, t.saving k ⊆ a.parts (k+1)) (N : ℕ)
    (hn : G.n ≤ N) (hm : G.m ≤ N) (hi : i ≤ N) (hr : t.residue ≤ N) :
    (a.traceWord t i).length ≤ 2*N+1+(2*N+1+N*bandWidth N)+entryWidth N := by
  let entry (k : ℕ) := setWord (t.bought k) ++ setWord (t.entry k) ++
    familyWord (t.flags k) ++ familyWord (t.saving k)
  let records (k : ℕ) := ((a.parts (k+1)).val.map fun C =>
    setWord C ++ setWord (t.stored k C) ++ setWord (t.connectors k C)).sort (· ≤ ·)
  let band (k : ℕ) := entry k ++ listWord id (records k)
  have hpart (k : ℕ) : (a.parts k).card ≤ N := (G.components_card_le_vertices _).trans hn
  have hf (k : ℕ) (hk : k ≤ i) : (t.flags k).card ≤ N :=
    (card_le_card (a.history_flags_subset h hk)).trans (hpart k)
  have hs (k : ℕ) (hk : k ≤ i) : (t.saving k).card ≤ N :=
    (card_le_card (hSaving k hk)).trans (hpart (k+1))
  have hfamily (S : Finset (Shore G)) (hS : S.card ≤ N) : (familyWord S).length ≤ 2*N+1+N*N := by
    have hh := familyWord_length_le S
    have hp := Nat.mul_le_mul hS hn
    omega
  have hentry (k : ℕ) (hk : k ≤ i) : (entry k).length ≤ entryWidth N := by
    have hh := hfamily _ (hf k hk)
    have hh' := hfamily _ (hs k hk)
    simp only [entry,entryWidth,List.length_append,setWord,List.length_ofFn]
    omega
  have hrecords (k : ℕ) : (listWord id (records k)).length ≤ 2*N+1+N*(N+2*N) := by
    have hk : (records k).length ≤ N := by
      simp only [records,Multiset.length_sort,Multiset.card_map]
      exact hpart (k+1)
    have ht := listWord_length_le id (records k) (N+2*N) (fun w hw => by
      obtain ⟨B,hB,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hw)
      simp only [id_eq,List.length_append,setWord,List.length_ofFn]
      omega)
    have hh := Nat.mul_le_mul_right (N+2*N) hk
    omega
  have hband (k : ℕ) (hk : k < i) : (band k).length ≤ bandWidth N := by
    have h₁ := hentry k hk.le
    have h₂ := hrecords k
    simp only [band,bandWidth,List.length_append]
    omega
  have hhist := listWord_length_le band (List.range i) (bandWidth N)
    (fun k hk => hband k (List.mem_range.mp hk))
  simp only [List.length_range] at hhist
  have hh := Nat.mul_le_mul_right (bandWidth N) hi
  have hhead := natWord_length_le t.residue
  have hentry' := hentry i le_rfl
  change (natWord t.residue ++ listWord band (List.range i) ++ entry i).length ≤ _
  simp only [List.length_append]
  omega

theorem trace_bound {t : Trace G} {i : ℕ} (h : a.ready t i) (N : ℕ)
    (hn : G.n ≤ N) (hm : G.m ≤ N) (hi : i ≤ N) (hr : t.residue ≤ N) :
    (a.traceWord t i).length ≤ 2*N+1+(2*N+1+N*bandWidth N)+entryWidth N :=
  a.trace_bound_of_history h.2.2.2.1
    (fun k hk C hC => (h.2.1.2.1 k (hk.trans_lt h.2.2.1) C hC).1) N hn hm hi hr

@[expose] def penaltyWidth (N : ℕ) : ℕ := (N+2)*N
@[expose] def terminalEntryWidth (N : ℕ) : ℕ :=
  N + 5 + (2*penaltyWidth N+1+penaltyWidth N*(2*N+1)) + (5+2*N)

theorem terminal_bound {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (hT : a.terminalAt t i C T) (N : ℕ) (hn : G.n ≤ N) (hm : G.m ≤ N) (hi : i ≤ N) :
    (G.terminalWord T).length ≤ N + 2*N+1+N*terminalEntryWidth N := by
  let encode (v : Shore G) := setWord v ++ natWord (T.demand v) ++
    listWord (fun i => natWord i.val) (T.penalty v).coords ++ listWord setWord (T.penalty v).cuts
  let ws := (T.blocks.val.map encode).sort (· ≤ ·)
  have hw : ws.length ≤ N := by
    simp only [ws,Multiset.length_sort,Multiset.card_map]
    exact (G.terminalBlocks_card_le hT).trans hn
  have henc (v : Shore G) (hv : v ∈ T.blocks) : (encode v).length ≤ terminalEntryWidth N := by
    have hdem := (a.terminalAt_terminalOK hT).1 v hv |>.2.1
    have hd : (natWord (T.demand v)).length ≤ 5 := (natWord_length_le _).trans (by omega)
    obtain ⟨ha,hb⟩ := a.terminalPenalty_lengths hT hv
    have ha' : (T.penalty v).coords.length ≤ penaltyWidth N :=
      ha.trans (Nat.mul_le_mul (Nat.add_le_add_right hi 2) hm)
    have hc := listWord_length_le (fun e : E G => natWord e.val) (T.penalty v).coords (2*N+1)
      (fun e _ => (natWord_length_le _).trans (by have := e.isLt; omega))
    have hcl := Nat.mul_le_mul_right (2*N+1) ha'
    have hcuts := listWord_length_le setWord (T.penalty v).cuts N
      (fun S _ => by simpa [setWord] using hn)
    have hcutsl := Nat.mul_le_mul_right N hb
    simp only [encode,terminalEntryWidth,List.length_append,setWord,List.length_ofFn]
    omega
  have hb := listWord_length_le id ws (terminalEntryWidth N) (fun w hw => by
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hw)
    exact henc v hv)
  have hmul := Nat.mul_le_mul_right (terminalEntryWidth N) hw
  change (setWord T.labels ++ listWord id ws).length ≤ _
  simp only [List.length_append,setWord,List.length_ofFn]
  omega

private def historyBase : ℕ := periodB + (2*(10^40 : ℕ)+1)

def terminalWireBound : Polynomial ℕ :=
  let N := Polynomial.C historyBase * (Polynomial.X + 1)
  let family := 2*N+1+N*N
  let entry := 2*N + 2*family
  let band := entry + 2*N+1+N*(N+2*N)
  let trace := 2*N+1+(2*N+1+N*band)+entry
  let penalty := (N+2)*N
  let record := N+5+(2*penalty+1+penalty*(2*N+1))+(5+2*N)
  let terminal := N+2*N+1+N*record
  trace + terminal + family + N

theorem ready_wire_lengths {t : Trace G} {i : ℕ} (h : a.ready t i) :
    (a.traceWord t i).length ≤ terminalWireBound.eval (graphWord G).length ∧
      ∀ C T, a.terminalAt t i C T →
        (a.traceWord t i ++ G.terminalWord T).length ≤ terminalWireBound.eval (graphWord G).length ∧
        ∀ U J, G.rowIndex T U J →
          (G.terminalWord T ++ familyWord U ++ setWord J).length ≤
            terminalWireBound.eval (graphWord G).length := by
  let L := (graphWord G).length
  let N := historyBase * (L+1)
  have hL : L ≤ N :=
    (Nat.le_succ L).trans (by
      simpa only [one_mul] using Nat.mul_le_mul_right (L+1)
        (show 1 ≤ historyBase by unfold historyBase; omega))
  have hn := (G.graph_vertices_le_length).trans hL
  have hm := (G.graph_labels_le_length).trans hL
  have hres : t.residue ≤ N := by
    have hlt : t.residue < periodB := h.2.2.2.1.1
    have hp : periodB ≤ historyBase := Nat.le_add_right _ _
    have hb : historyBase ≤ N := by
      simpa only [mul_one] using Nat.mul_le_mul_left historyBase (show 1 ≤ L+1 by omega)
    exact hlt.le.trans (hp.trans hb)
  have hi : i ≤ N := by
    have hb := (le_of_lt h.2.2.1).trans (G.grid_count_le_length h.1.2.1 h.1.2.2)
    let k := (10^40 : ℕ)
    have he : 1 + k*(2*L+1) ≤ (2*k+1)*(L+1) := by
      calc
        _ = (2*k)*L+(k+1) := by ring
        _ ≤ (2*k+1)*L+(2*k+1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
        _ = _ := by ring
    exact hb.trans (he.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  let tCap := 2*N+1+(2*N+1+N*bandWidth N)+entryWidth N
  let kCap := N+2*N+1+N*terminalEntryWidth N
  let fCap := 2*N+1+N*N
  have hb : terminalWireBound.eval L = tCap + kCap + fCap + N := by
    simp only [terminalWireBound,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat,
      tCap,kCap,fCap,entryWidth,bandWidth,terminalEntryWidth,penaltyWidth,N]
  have ht := a.trace_bound h N hn hm hi hres
  change (a.traceWord t i).length ≤ tCap at ht
  refine ⟨by rw [hb]; omega,fun C T hT => ?_⟩
  have hterm := a.terminal_bound hT N hn hm hi
  change (G.terminalWord T).length ≤ kCap at hterm
  refine ⟨by rw [List.length_append,hb]; omega,fun U J hJ => ?_⟩
  have hU := (card_le_card hJ.1).trans ((G.terminalBlocks_card_le hT).trans hn)
  have hf := familyWord_length_le U
  have hm' := Nat.mul_le_mul hU hn
  have hf' : (familyWord U).length ≤ fCap := by
    dsimp only [fCap]
    omega
  rw [hb]
  simp only [List.length_append,setWord,List.length_ofFn]
  omega

end Climb
end Graph
end WeightedECSS
