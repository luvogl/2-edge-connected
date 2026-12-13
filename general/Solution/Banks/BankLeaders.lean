module

public import Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Graph.ComponentEdges
import Solution.Machines.QueryFields
import Mathlib.Tactic

/-! Give each complementary quotient adjacency a stable physical representative. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def Data.earlier (a : Data) (e f : E a.input.G) : Prop :=
  f < e ∧ hasBankWitness ⟨⟨a,e⟩,f⟩

private def Data.leaders (a : Data) : Edges a.input.G :=
  a.options.filter fun e => e ∈ a.input.G.internal a.input.X (a.input.U.biUnion id) ∧ ¬ ∃ f, a.earlier e f

private theorem bank_equiv_symm {G : Graph} {F : Edges G} {e f : E G} (h : G.sameLocalBank F e f) :
    G.sameLocalBank F f e := fun _ hD => (h _ hD).symm

private theorem bank_equiv_trans {G : Graph} {F : Edges G} {e f g : E G}
    (h : G.sameLocalBank F e f) (j : G.sameLocalBank F f g) : G.sameLocalBank F e g :=
  fun _ hD => (h _ hD).trans (j _ hD)

private theorem bank_equiv_preserves_eligible (a : Data) (hU : a.input.U ⊆ a.input.G.components a.input.F)
    {e f : E a.input.G} (he : e ∈ a.input.G.internal a.input.X (a.input.U.biUnion id)) (hf : f ∈ a.input.X)
    (hBank : a.input.G.sameLocalBank a.input.F e f) :
    f ∈ a.input.G.internal a.input.X (a.input.U.biUnion id) := by
  let G := a.input.G
  let F := a.input.F
  let U := a.input.U
  obtain ⟨heX,heL,heR⟩ := mem_filter.mp he
  have hL := (G.mem_biUnion_components_iff hU _).mp heL
  have hR := (G.mem_biUnion_components_iff hU _).mp heR
  change a.input.G.bankEndpoint a.input.F e false ∈ a.input.U at hL
  change a.input.G.bankEndpoint a.input.F e true ∈ a.input.U at hR
  have toShore (side : Bool) (h : G.bankEndpoint F f side ∈ U) :
      (G.arcEnds (f,side)).1 ∈ U.biUnion id := (G.mem_biUnion_components_iff hU _).mpr h
  rcases (G.sameLocalBank_iff_endpoints (a.between e heX) (a.between f hf)).mp hBank with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have hh0 : a.input.G.bankEndpoint a.input.F f false ∈ a.input.U := h0 ▸ hL
    have hh1 : a.input.G.bankEndpoint a.input.F f true ∈ a.input.U := h1 ▸ hR
    exact mem_filter.mpr ⟨hf,toShore false hh0,toShore true hh1⟩
  · have hh0 : a.input.G.bankEndpoint a.input.F f false ∈ a.input.U := h1 ▸ hR
    have hh1 : a.input.G.bankEndpoint a.input.F f true ∈ a.input.U := h0 ▸ hL
    exact mem_filter.mpr ⟨hf,toShore false hh0,toShore true hh1⟩

private theorem leader_bank_unique (a : Data) {e f : E a.input.G} (he : e ∈ a.leaders) (hf : f ∈ a.leaders)
    (h : a.input.G.sameLocalBank a.input.F e f) : e = f := by
  rcases lt_trichotomy e f with hlt | hEq | hgt
  · have hx := (Data.options_mem.mp (mem_filter.mp hf).1).1
    exact ((mem_filter.mp hf).2.2 ⟨e,hlt,hx,(mem_filter.mp he).1,bank_equiv_symm h⟩).elim
  · exact hEq
  · have hx := (Data.options_mem.mp (mem_filter.mp he).1).1
    exact ((mem_filter.mp he).2.2 ⟨f,hgt,hx,(mem_filter.mp hf).1,h⟩).elim

private theorem complementary_has_leader (a : Data) (hU : a.input.U ⊆ a.input.G.components a.input.F)
    {e : E a.input.G} (he : e ∈ a.complementary) :
    ∃ f ∈ a.leaders, a.input.G.sameLocalBank a.input.F e f := by
  let A := a.options.filter fun f => a.input.G.sameLocalBank a.input.F e f
  obtain ⟨heIn,f,_,hf,hBank⟩ := (complementary_iff ⟨a,e⟩).mp he
  have hA : A.Nonempty := ⟨f,mem_filter.mpr ⟨hf,hBank⟩⟩
  let l := A.min' hA
  have hL : l ∈ A := A.min'_mem hA
  obtain ⟨hl,hlBank⟩ := mem_filter.mp hL
  have hIn := bank_equiv_preserves_eligible a hU heIn (Data.options_mem.mp hl).1 hlBank
  refine ⟨l,mem_filter.mpr ⟨hl,hIn,?_⟩,hlBank⟩
  rintro ⟨k,hk,_,hkO,hkBank⟩
  have hh : k ∈ A := mem_filter.mpr ⟨hkO,bank_equiv_trans hlBank hkBank⟩
  exact (not_lt_of_ge (A.min'_le k hh)) hk

private theorem leader_complementary (a : Data) {e : E a.input.G} (he : e ∈ a.leaders) :
    e ∈ a.complementary := by
  obtain ⟨heOpt,heInside,_⟩ := mem_filter.mp he
  have hX := (Data.options_mem.mp heOpt).1
  exact (complementary_iff ⟨a,e⟩).mpr ⟨heInside,e,hX,heOpt,fun _ _ => Iff.rfl⟩

private theorem leader_eligible (a : Data) {e : E a.input.G} (he : e ∈ a.leaders) :
    e ∈ a.input.G.internal a.input.X (a.input.U.biUnion id) :=
  (complementary_iff ⟨a,e⟩).mp (leader_complementary a he) |>.1

private def earlierOption : WordQuery labelPairWord (fun a => [decide (a.1.1.earlier a.1.2 a.2)]) :=
  let raw := WordQuery.id labelPairWord
  ((raw.left.natValue.compareNat raw.right.left.natValue).andBit bankWitnessQuery).castOutput fun a => by
    congr 1
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr (by rfl)

private def leaderBit : WordQuery labelIndexWord (fun a => [decide (a.2 ∈ a.1.leaders)]) :=
  let raw := WordQuery.id labelIndexWord
  let chosen := raw.left.maskBit raw.right.right
  let early := (labelIndexTicks.pair raw).checkExists (n := fun a => a.1.input.G.m) (dataWord := labelIndexWord)
    (p := fun a (f : E a.1.input.G) => a.1.earlier a.2 f) earlierOption
  ((chosen.andBit labelEligible).andBit early.notBit).castOutput fun a => by
    congr 1
    rw [← decide_not,← Bool.decide_and,← Bool.decide_and]
    exact decide_eq_decide.mpr (by simp only [Data.leaders,mem_filter,and_assoc])

private def leaderMask : WordQuery Data.labelWord (fun a => setWord a.leaders) :=
  let raw := WordQuery.id Data.labelWord
  let width := raw.left.pipe dataLabelTicks
  ((width.pair raw).writeMask (n := fun a => a.input.G.m) (dataWord := Data.labelWord)
    (p := fun a (e : E a.input.G) => e ∈ a.leaders) leaderBit).castOutput fun a => by
      congr 1
      ext e
      simp

end WeightedECSS.Bank
