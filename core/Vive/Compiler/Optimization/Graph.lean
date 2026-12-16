-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Dispatch
import Vive.Compiler.Optimization.Demand
import Vive.Compiler.Optimization.Convergence
import Vive.Compiler.Optimization.Intervals
import Vive.Compiler.Optimization.Fusion
import Vive.Compiler.Optimization.LoanFlow
import Vive.Compiler.Optimization.Retention
import Vive.Compiler.Optimization.TagEntry
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.FrameOccupancy.Composition.Frames
import Vive.Core.Check.Flow
import Vive.Analysis.Reachable

/-! Check a pair of worker tables. Pair the sites reachable in the target
unless the source analysis proves them unreachable. Each worker has a
projection of its private locals. Calls require visible actual operands. -/

namespace Vive.Compiler.Optimization
open Core Reference Visibility Correspondence
open FrameOccupancy Correspondence.Frame
open Analysis.Reachable

structure Information where
  tags : Option (Thunk (Option (Array (Option Tags.Table))))
  intervals : Thunk (Option (Array (Option Intervals.Row)))
  rows : Thunk Composition.Rows
  values : Thunk (Option (Array (Option WordFlow.State)))
  loans : Thunk (Option (Array (Option Loans.Facts)))

def Information.track (a : CheckedProc) (kept : Thunk CallFrame.Plan) (seed : Homes.Facts) (rows : Thunk Composition.Rows)
    (tags : Option (Thunk (Option (Array (Option Tags.Table))))) : Information :=
  let loans := Loans.table kept a
  { tags
    intervals := Thunk.mk fun _ => Intervals.infer kept a seed
    rows
    values := Thunk.mk fun _ => WordFlow.infer kept a seed loans
    loans }

/-- Share the analyses across all sites of a procedure. Force one only
when a proposed rewrite needs its result. -/
@[noinline] def information (source : Program) (p : Checked) (a : CheckedProc)
    (plan : Thunk CallFrame.Plan := Thunk.mk fun _ => CallFrame.infer p)
    (kept : Thunk CallFrame.Plan := preserved p) (seed : Homes.Facts := []) (mode : Assumptions := .frame) : Information :=
  let rows := Thunk.mk fun _ => (Check.flowStates source a.decl a.code p.withoutErr plan.get).toOption.getD #[]
  Information.track a kept seed rows (if mode = .unrestricted then some (Tags.table p a kept) else none)

def Information.site (f : Information) (records : List Record) (worker : CheckedProc) (pc : Nat) : Point where
  records
  worker
  pc
  shape := Thunk.mk fun _ => match f.tags with
    | none => Composition.factsAt records worker.decl f.rows.get pc
    | some table => Tags.shape (Flow.row table.get pc) worker.decl.slots.length
  copies := Thunk.mk fun _ => (Flow.row f.values.get pc).words
  fieldWords := Thunk.mk fun _ => (Flow.row f.values.get pc).fields
  loans := Thunk.mk fun _ => Flow.row f.loans.get pc
  cells := Thunk.mk fun _ => (Flow.row f.values.get pc).cells
  intervals := Thunk.mk fun _ => Flow.row f.intervals.get pc

def shapes (source : Scope) (p : Checked) (a : CheckedProc) (pc : Nat) (seed : Homes.Facts := []) :=
  (information source.program p a (kept := preserved p source.mode) (seed := seed) (mode := source.mode)).site p.records a pc

def sites (source : Scope) (p : Checked) (a : CheckedProc) (seed : Homes.Facts) : Sites :=
  fun pc => shapes source p a pc seed

private def next (hints : ExitHints) (graph : Checked) (before : Option Instr) : Instr → List Nat
  | .step (.call ..) y n =>
    match before with
    | some (.step (.call name _ _ ws) ..) =>
      ([true,false].filter (allowed hints graph name ws)).map fun ok => if ok then y else n
    | _ => [y,n]
  | ins => ins.successors

def edges (hints : ExitHints) (graph : Checked) (a b : CheckedProc) (pc : Nat) : Result (List Nat) :=
  .ok <| (b.code[pc]?).elim [] (next hints graph a.code[pc]?)

abbrev Reached (graph : Checked) (a b : CheckedProc) := Reach [0] (edges (Optimizer.silentReturns graph) graph a b)

theorem Reached.entry : Reached p a b 0 := .root (by simp)

theorem Reached.jump (prior : Reached p a b pc) (site : b.code[pc]? = some (.jump dst)) :
    Reached p a b dst :=
  .step prior (by simp [edges,site,next,Instr.successors,Instr.edges] : edges (Optimizer.silentReturns p) p a b pc = .ok [dst]) (by simp)

theorem Reached.branch (prior : Reached p a b pc) (caller : a.code[pc]? = some (.step (.call name ts args ws) sy sn))
    (target : b.code[pc]? = some (.step (.call worker ts args us) ty tn)) (legal : allows p name ws ok) :
    Reached p a b (if ok then ty else tn) := by
  let destinations := ([true,false].filter (allows p name ws)).map fun ok => if ok then ty else tn
  apply Reach.step prior (show edges (Optimizer.silentReturns p) p a b pc = .ok destinations by simp only [edges,caller,target]; rfl)
  exact List.mem_map.mpr ⟨ok,List.mem_filter.mpr ⟨by cases ok <;> simp,legal⟩,rfl⟩

theorem Reached.performed (prior : Reached p a b pc) (site : b.code[pc]? = some ins)
    (ran : perform ins policy s mem = .ok out) : Reached p a b out.pc := by
  cases ins with
  | ret _ | fault => cases ran
  | jump _ => cases ran; exact prior.jump site
  | step op y n =>
    dsimp only [perform] at ran
    cases raw : runOp policy s mem op <;> rw [raw] at ran
    · contradiction
    · cases ran
      have usual : edges (Optimizer.silentReturns p) p a b pc = .ok (Instr.successors (.step op y n)) := by
        simp only [edges,site]
        cases op <;> first | rfl | contradiction
      exact .step prior usual (runOp_successor raw)

inductive Rule (exit : Bool → Bool) (graph : Checked) (proc target : CheckedProc) (workers : List Worker)
    (positions : Positions) (views : Sites) (pc : Nat) : Relation → Instr → Instr → Prop where
  | local_ (step : Action (rel pc) rel (views pc) i j) : Rule exit graph proc target workers positions views pc rel i j
  | demanded (c : Capture) (shown : (positions pc).visible c.slot)
      (removed : Removed (positions pc) (positions y) (views pc) d) (later : demanded target c pc) :
      Rule exit graph proc target workers positions views pc (visible positions) (.step (c.op d) y n) (.jump y)
  | expanded (plan : Expansion graph proc (views pc) i)
      (safe : ∀ dst ∈ j.successors, Omission.Safe plan.omitted (views pc) (positions dst))
      (reads : Composition.Ready (views pc).records (views pc).shape.get plan.action)
      (step : Local (positions pc) positions (views pc) (.step plan.action plan.yes plan.no) j) :
      Rule exit graph proc target workers positions views pc (visible positions) i j
  | converged (path : Convergence.Fork proc views (positions pc) (positions dst) pc x z y n dst) :
      Rule exit graph proc target workers positions views pc (visible positions) (.step (.cmp fn x z) y n) (.jump dst)
  | ret (ok) (accept : exit ok) : Rule exit graph proc target workers positions views pc rel (.ret ok) (.ret ok)
  | fault (order : proc.priorityGroupsAt pc = target.priorityGroupsAt pc) :
      Rule exit graph proc target workers positions views pc rel .fault .fault
  | call (w : Worker) (src dst : Arm) (transfer : Invocation graph workers (positions pc) positions (views pc) w src dst ts xs)
      (resume : Resumes positions rel pc xs dst) (order : proc.priorityGroupsAt pc = target.priorityGroupsAt pc) :
      Rule exit graph proc target workers positions views pc rel (src.ins w.source ts xs) (dst.ins w.name ts xs)

def publishes (hints : ExitHints) (proc : CheckedProc) (m : Hidden) (ok : Bool) :=
  accepts hints proc ok && m.all (proc.decl.args.length ≤ ·)

def Possible (source : Scope) (p : Checked) (a : CheckedProc) (seed : Homes.Facts) (pc : Nat) :=
  Flow.mayVisit (WordFlow.infer (preserved p source.mode) a seed) pc = true

abbrev Valid (source : Scope) (p : Checked) (workers : List Worker) (seed : Homes.Facts) (positions : Positions)
    (rel : Relation) (a b : CheckedProc) (pc : Nat) :=
  Possible source p a seed pc →
    ∃ i j, a.code[pc]? = some i ∧ b.code[pc]? = some j ∧
      Rule (publishes (Optimizer.silentReturns p) a (positions pc)) p a b workers positions (sites source p a seed) pc rel i j

structure Body (source : Scope) (p : Checked) (workers : List Worker) (seed : Homes.Facts) (a b : CheckedProc) where
  positions : Positions
  relation : Relation
  entry : ∀ s, relation 0 s s
  agrees : ∀ {pc s t}, relation pc s t → Agree (positions pc) s t
  layout : Link.SameFrame a.decl b.decl
  leaf : a.decl.nativeLeaf = b.decl.nativeLeaf
  sites : a.decl.nativeLeaf = none → ∀ pc, Reached p a b pc → Valid source p workers seed positions relation a b pc

def Covered (source : Scope) (p q : Checked) (workers : List Worker) (w : Worker) : Prop :=
  ∃ a b, p.findProc? w.source = some a ∧ q.findProc? w.name = some b ∧ Nonempty (Body source p workers w.seed a b)

/-- Every callee at an admitted site has its own corresponding worker,
including recursive targets. External leaf identities agree. -/
structure Projection (source : Scope) (p q : Checked) (root : String) where
  entries : List Worker
  rootMem : Worker.ordinary root ∈ entries
  local_ : (p.findProc? root).any (·.decl.nativeLeaf.isNone) = true
  lookup : ∀ w ∈ entries, Covered source p q entries w

end Vive.Compiler.Optimization
