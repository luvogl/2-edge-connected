module

public import Solution.Ascending.BandTables
public import Solution.Ascending.ResetInput
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.GraphPrefix
import Solution.Machines.GuidePrefix
import Solution.Optimization.RationalQueries
import Solution.Optimization.RationalPowers
import Mathlib.Tactic

/-! Decode the fixed inputs of the ascending pass and share the band table
between its planning and purchase routines. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS
open Graph

structure AscendingInput where
  G : Graph
  g : Guide G
  d : Guide G
  p : Grid
  valid : (⟨d,p,realPoint g⟩ : Climb G).valid

@[reducible, expose] def AscendingInput.climb (x : AscendingInput) : Climb x.G :=
  ⟨x.d,x.p,realPoint x.g⟩

@[expose] def AscendingInput.word (x : AscendingInput) : Word :=
  graphWord x.G ++ guideWord x.g ++ guideWord x.d ++ x.p.word

@[expose] def AscendingInput.context (x : AscendingInput) : Word :=
  frameWord (graphWord x.G) (frameWord (guideWord x.g) (frameWord (guideWord x.d)
    (frameWord (List.replicate x.p.count true)
      (frameWord (ratWord (x.p.top 0)) (x.climb.bandTable (x.p.count+1))))))

def ascendingContext : WordQuery AscendingInput.word AscendingInput.context :=
  let raw := WordQuery.id AscendingInput.word
  let G := raw.mapOutput Machine.graphPrefix fun x => by
    simpa only [AscendingInput.word,List.append_assoc] using
      Machine.runs_graphPrefix x.G (guideWord x.g ++ guideWord x.d ++ x.p.word)
  let g := raw.mapOutput Machine.graphGuide fun x => by
    simpa only [AscendingInput.word,List.append_assoc] using
      Machine.runs_graphGuide x.G x.g (guideWord x.d ++ x.p.word)
  let tail := raw.mapOutput Machine.dropGraphGuide fun x => by
    simpa only [AscendingInput.word,List.append_assoc] using
      Machine.runs_dropGraphGuide x.G x.g (guideWord x.d ++ x.p.word)
  let d := (G.append tail).mapOutput Machine.graphGuide fun x =>
    Machine.runs_graphGuide x.G x.d x.p.word
  let fields := (raw.mapOutput Machine.readResetInput fun x =>
    Machine.runs_readResetInput x.G x.g x.d x.p x.valid.2.1 x.valid.2.2).right.left
  let count := fields.left
  let top := fields.right
  let table := (count.nextTicks.pair (G.pair (d.pair top))).mapOutput Machine.bandTable
    (fun x => Machine.runs_bandTable x.climb (x.p.count+1))
  G.pair (g.pair (d.pair (count.pair (top.pair table))))

namespace WordQuery

variable {T : Type} {input : T → Word} {x : T → AscendingInput} {j : T → ℕ}

def climbGraph (q : WordQuery input (fun t => (x t).context)) : WordQuery input (fun t => graphWord (x t).G) :=
  q.left

def climbGuide (q : WordQuery input (fun t => (x t).context)) : WordQuery input (fun t => guideWord (x t).g) :=
  q.right.left

def climbPrice (q : WordQuery input (fun t => (x t).context)) : WordQuery input (fun t => guideWord (x t).d) :=
  q.right.right.left

def climbCount (q : WordQuery input (fun t => (x t).context)) : WordQuery input (fun t => List.replicate (x t).p.count true) :=
  q.right.right.right.left

def climbRows (q : WordQuery input (fun t => (x t).context)) :
    WordQuery input (fun t => (x t).climb.bandTable ((x t).p.count+1)) :=
  q.right.right.right.right.right

private theorem grid_top_eq (p : Grid) (j : ℕ) : p.top j = p.top 0 * qGrid ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [p.top_succ,ih,pow_succ,mul_assoc]

def climbTop (q : WordQuery input (fun t => (x t).context))
    (idx : WordQuery input (fun t => List.replicate (j t) true)) : WordQuery input (fun t => ratWord ((x t).p.top (j t))) :=
  let power := idx.mapOutput (Machine.unaryPowerRat qGrid) fun t => by
    simpa only [List.length_replicate] using Machine.runs_unaryPowerRat qGrid (List.replicate (j t) true)
  (q.right.right.right.right.left.mulRat power).castOutput fun t => congrArg ratWord (grid_top_eq _ _).symm

end WordQuery
end WeightedECSS
