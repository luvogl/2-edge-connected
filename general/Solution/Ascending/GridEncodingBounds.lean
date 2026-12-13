module

public import Solution.Ascending.GridPrices
public import Solution.Machines.BinaryMultiplication
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

/-! The two nonempty end bands fit between positive input prices. Their
binary lengths therefore bound the number of intervening grid bands. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem graph_vertices_le_length : G.n ≤ (graphWord G).length := by
  simp [graphWord]

theorem graph_labels_le_length : G.m ≤ (graphWord G).length := by
  let row (e : E G) := natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)
  have hl (ws : List Word) (h : ∀ w ∈ ws, w ≠ []) : ws.length ≤ ws.flatten.length := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have hn : 0 < w.length := List.length_pos_iff.mpr (h w List.mem_cons_self)
      have hr := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      simp only [List.length_cons,List.flatten_cons,List.length_append]
      omega
  have hn : ∀ w ∈ List.ofFn row, w ≠ [] := by
    intro w hw
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hw
    simp [row,ratWord]
  have h := hl (List.ofFn row) hn
  simp only [List.length_ofFn] at h
  change G.m ≤ (List.replicate G.n true ++ [false] ++ natWord G.m ++ (List.ofFn row).flatten).length
  simp only [List.length_append,List.length_replicate,List.length_singleton]
  omega

theorem price_bits_le_length (e : E G) :
    (Computability.encodeNat (G.c e).num.natAbs).length ≤ (graphWord G).length ∧
      (Computability.encodeNat (G.c e).den).length ≤ (graphWord G).length := by
  let row (e : E G) := natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)
  have hmem : row e ∈ List.ofFn row := List.mem_ofFn.mpr ⟨e,rfl⟩
  have hrow : (row e).length ≤ (List.ofFn row).flatten.length := by
    rw [List.length_flatten]
    exact List.single_le_sum (l := (List.ofFn row).map List.length)
      (fun p _ => Nat.zero_le p) _ (List.mem_map.mpr ⟨_,hmem,rfl⟩)
  have hgraph : (List.ofFn row).flatten.length ≤ (graphWord G).length := by
    change _ ≤ (List.replicate G.n true ++ [false] ++ natWord G.m ++ (List.ofFn row).flatten).length
    simp only [List.length_append,List.length_replicate,List.length_singleton]
    omega
  have hr := hrow.trans hgraph
  dsimp only [row,natWord,ratWord] at hr
  simp only [List.length_append,List.length_cons,List.length_replicate] at hr
  omega

theorem price_input_range {e : E G} (he : 0 < G.c e) :
    (1 : ℚ) / 2^(graphWord G).length ≤ G.c e ∧ G.c e ≤ 2^(graphWord G).length := by
  let l := (graphWord G).length
  obtain ⟨hn,hd⟩ := G.price_bits_le_length e
  have hbits (v : ℕ) (hv : (Computability.encodeNat v).length ≤ l) : v < 2 ^ l := by
    have hh := binary_word_value_lt_pow (Computability.encodeNat v)
    rw [binaryValue_encode] at hh
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) hv)
  have hnum := hbits _ hn
  have hden := hbits _ hd
  have hp : (0 : ℚ) < (G.c e).den := by exact_mod_cast (G.c e).den_pos
  have hnpos : 0 < (G.c e).num := Rat.num_pos.mpr he
  have ha : (G.c e).num.natAbs < 2^l := hnum
  have hb : (0 : ℚ) < 2^l := by positivity
  have hdq : ((G.c e).den : ℚ) ≤ (2 : ℚ)^l := by exact_mod_cast hden.le
  have hnq : ((G.c e).num : ℚ) ≤ (2 : ℚ)^l := by
    have h := (Int.natAbs_of_nonneg hnpos.le)
    exact_mod_cast (show (G.c e).num ≤ (2 ^ l : ℕ) by rw [← h]; exact_mod_cast ha.le)
  rw [← Rat.num_div_den (G.c e)]
  refine ⟨?_,?_⟩
  · have hh : (1 : ℚ) ≤ (G.c e).num := by exact_mod_cast (show 1 ≤ (G.c e).num by omega)
    exact ((one_div_le_one_div_of_le hp hdq)).trans
      ((div_le_div_iff_of_pos_right hp).mpr hh)
  · apply (div_le_iff₀ hp).mpr
    exact hnq.trans (le_mul_of_one_le_right hb.le (by exact_mod_cast (G.c e).den_pos))

theorem two_le_gridPower : (2 : ℚ) ≤ qGrid ^ (10^40 : ℕ) := by
  unfold qGrid
  calc
    _ = 1 + ((10^40 : ℕ) : ℚ) * (1 / (10^40 : ℚ)) := by norm_num
    _ ≤ _ := one_add_mul_le_pow (by norm_num) _

private theorem bounded_grid_power {n L : ℕ} (h : qGrid ^ n ≤ qGrid * (2 : ℚ)^L) :
    n ≤ (10^40 : ℕ) * (L+2) := by
  by_contra! hlarge
  have hlo : (2 : ℚ)^(L+2) ≤ qGrid^n := calc
    _ ≤ (qGrid^(10^40 : ℕ))^(L+2) := pow_le_pow_left₀ (by norm_num) two_le_gridPower _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ qGrid_gt_one.le hlarge.le
  have hq : qGrid < (4 : ℚ) := by norm_num [qGrid]
  have hlt : qGrid * (2 : ℚ)^L < (2 : ℚ)^(L+2) := by
    rw [pow_add,mul_comm ((2 : ℚ)^L)]
    exact mul_lt_mul_of_pos_right (by simpa) (by positivity)
  exact (not_lt_of_ge (hlo.trans h)) hlt

theorem grid_first_le_length {d : Guide G} {p : Grid} (hd : G.admissible d) (hp : G.bands d p) :
    p.first.natAbs ≤ (10^40 : ℕ) * ((graphWord G).length+2) := by
  let L := (graphWord G).length
  obtain ⟨e,he⟩ := hp.2.2.2.1
  obtain ⟨hlo,hup⟩ := (mem_filter.mp he).2
  have hq : (0 : ℚ) < qGrid := zero_lt_one.trans qGrid_gt_one
  have hpos : 0 < d e := (div_pos (p.top_pos hp.1 0) hq).trans hlo
  have hel : e ∈ G.links := by
    rw [G.mem_links_iff]
    intro hec
    exact hpos.ne' (hd.1 e ((G.mem_free_iff e).mpr hec))
  obtain ⟨f,hf⟩ := (hd.2 e hel).2
  have hpRange : (1 : ℚ)/2^L ≤ d e ∧ d e ≤ (2 : ℚ)^L := hf.symm ▸ G.price_input_range (hf ▸ hpos)
  cases heq : p.first with
  | ofNat n =>
    have ht : qGrid^n ≤ p.top 0 := by
      simp only [Grid.top,Nat.cast_zero,add_zero,heq]
      exact le_mul_of_one_le_left (pow_nonneg hq.le _) hp.1
    have hh := ((div_lt_iff₀ hq).mp hlo).le.trans (mul_le_mul_of_nonneg_right hpRange.2 hq.le)
    rw [mul_comm] at hh
    exact bounded_grid_power (ht.trans hh)
  | negSucc n =>
    have ht : p.top 0 = p.phase / qGrid^(n+1) := by
      simp only [Grid.top,Nat.cast_zero,add_zero,heq,zpow_negSucc,div_eq_mul_inv]
    have hpow : 0 < qGrid^(n+1) := pow_pos hq _
    have hlow := hpRange.1.trans hup
    rw [ht,le_div_iff₀ hpow,one_div_mul_eq_div,div_le_iff₀ (by positivity : 0 < (2:ℚ)^L)] at hlow
    exact bounded_grid_power (hlow.trans (mul_le_mul_of_nonneg_right hp.2.1.le (by positivity)))

theorem grid_count_le_length {d : Guide G} {p : Grid} (hd : G.admissible d) (hp : G.grid d p) :
    p.count ≤ 1 + (10^40 : ℕ) * (2 * (graphWord G).length + 1) := by
  let K := (10^40 : ℕ)
  let L := (graphWord G).length
  obtain ⟨ha,_,hn,hfirst,hlast,_⟩ := hp.1
  obtain ⟨e,he⟩ := hfirst
  obtain ⟨f,hf⟩ := hlast
  obtain ⟨hlo,hup⟩ := (mem_filter.mp he).2
  obtain ⟨hlo',_⟩ := (mem_filter.mp hf).2
  have hq : (0 : ℚ) < qGrid := zero_lt_one.trans WeightedECSS.qGrid_gt_one
  have hepos : 0 < d e := (div_pos (p.top_pos ha 0) hq).trans hlo
  have hfpos : 0 < d f := (div_pos (p.top_pos ha (p.count-1)) hq).trans hlo'
  have hel : e ∈ G.links := by
    rw [G.mem_links_iff]
    intro hec
    exact hepos.ne' (hd.1 e ((G.mem_free_iff e).mpr hec))
  have hfl : f ∈ G.links := by
    rw [G.mem_links_iff]
    intro hfc
    exact hfpos.ne' (hd.1 f ((G.mem_free_iff f).mpr hfc))
  obtain ⟨e',he'⟩ := (hd.2 e hel).2
  obtain ⟨f',hf'⟩ := (hd.2 f hfl).2
  have hloPrice : (1 : ℚ)/2^L ≤ d e := he'.symm ▸ (G.price_input_range (he' ▸ hepos)).1
  have hhiPrice : d f ≤ (2 : ℚ)^L := hf'.symm ▸ (G.price_input_range (hf' ▸ hfpos)).2
  have htop : p.top (p.count-1) = p.top 0 * qGrid ^ (p.count-1) := by
    let n := p.count - 1
    change p.top n = p.top 0 * qGrid ^ n
    induction n with
    | zero => simp
    | succ n ih => rw [p.top_succ,ih,pow_succ,mul_assoc]
  have hpow : qGrid ^ (p.count-1) < qGrid * (2:ℚ)^(2*L) := by
    have hmul := (div_lt_iff₀ hq).mp hlo'
    rw [htop] at hmul
    have hh : (1 / (2:ℚ)^L) * qGrid ^ (p.count-1) < (2:ℚ)^L * qGrid :=
      (mul_le_mul_of_nonneg_right (hloPrice.trans hup) (pow_nonneg hq.le _)).trans_lt
        (hmul.trans_le (mul_le_mul_of_nonneg_right hhiPrice hq.le))
    rw [one_div_mul_eq_div] at hh
    have ht := (div_lt_iff₀ (pow_pos (by norm_num : (0:ℚ) < 2) L)).mp hh
    convert ht using 1
    rw [Nat.mul_comm 2 L,pow_mul,pow_two]
    ring
  change p.count ≤ 1 + K * (2 * L + 1)
  by_contra! h
  have hb : K*(2*L+1) ≤ p.count-1 := by omega
  have hb' : (2:ℚ)^(2*L+1) ≤ qGrid ^ (p.count-1) := by
    calc
      _ ≤ (qGrid^K)^(2*L+1) := pow_le_pow_left₀ (by norm_num) two_le_gridPower _
      _ = qGrid^(K*(2*L+1)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ WeightedECSS.qGrid_gt_one.le hb
  have hq₂ : qGrid ≤ 2 := by norm_num [qGrid]
  have hq₃ : qGrid * (2:ℚ)^(2*L) ≤ (2:ℚ)^(2*L+1) := by
    rw [pow_succ,mul_comm qGrid]
    exact mul_le_mul_of_nonneg_left hq₂ (by positivity)
  exact (not_lt_of_ge hb') (hpow.trans_le hq₃)

end Graph
end WeightedECSS
