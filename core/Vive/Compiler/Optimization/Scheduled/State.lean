-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Workers

/-! Retain each caller’s slot relation across the actual call stack.
At return all slots are visible. At entry only the supplied argument
frame needs its declared shape. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (keys Rows Context state Process)

structure Live (p : Checked) (policy : RunPolicy) (a b : CheckedProc) (pc : Nat) (s t : Slots) (ls rs : Rows) : Prop where
  past : Prior p policy a pc s
  here : Here b pc
  agree : Agree (positions p a b pc) s t
  width : ls.size = a.decl.slots.length
  banks : keys ls = keys rs

theorem Live.keep (live : Live p policy a b pc s t ls rs) (past : Prior p policy a dst s')
    (here : Here b dst) (agree : Agree (positions p a b dst) s' t') (left : keys l = keys ls) (right : keys r = keys rs) :
    Live p policy a b dst s' t' l r :=
  ⟨past,here,agree,(Banks.keys_size left).trans live.width,left.trans (live.banks.trans right.symm)⟩

inductive Chain (p : Checked) (policy : RunPolicy) (names : Names) : Nat → Context → Context → Prop where
  | root {a b : CheckedProc} (member : a ∈ p.procs) (code : Body p names a b) : Chain p policy names a.decl.args.length a b
  | push {a b : Context} {c d : CheckedProc} (prev : Chain p policy names total a b)
      (live : Live p policy a.proc b.proc pc s t ls rs)
      (left : a.proc.code[pc]? = some (.step (.call name ty xs []) y n))
      (right : b.proc.code[pc]? = some (.step (.call name ty xs []) y n))
      (visible : ∀ i ∈ xs, (positions p a.proc b.proc pc).visible i)
      (marks : Covered (positions p a.proc b.proc pc) (positions p a.proc b.proc) y n)
      (member : c ∈ p.procs) (code : Body p names c d) (count : c.decl.args.length = xs.length) :
      Chain p policy names total (a.call c pc s xs y n cut kept ls tail) (b.call d pc t xs y n cut kept rs tail)

theorem Chain.code (path : Chain p policy names total a b) : Body p names a.proc b.proc := by
  cases path <;> assumption

theorem Chain.member (path : Chain p policy names total a b) : a.proc ∈ p.procs := by
  cases path <;> assumption

inductive Paired (p : Checked) (policy : RunPolicy) (names : Names) (total : Nat) : Process → Process → Prop where
  | done (same : keys ls = keys rs) : Paired p policy names total (some (.returned (.returned ok slots) held ls,w)) (some (.returned (.returned ok slots) held rs,w))
  | error : Paired p policy names total none none
  | next (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs) :
      Paired p policy names total (state a pc s held ls w) (state b pc t held rs w)

theorem Paired.result (rel : Paired p policy names total left right) : Banks.observe Banks.result left = Banks.observe Banks.result right := by
  cases rel with
  | error | next => rfl
  | done eq => exact congrArg some (Banks.receipts eq)

theorem Certificate.initial (c : Certificate p q root expand) (typed : FrameOccupancy.Composition.Inputs p.records c.worker.before.decl input) :
    Paired p policy c.names c.worker.before.decl.args.length (some (Scheduler.boot c.worker.before input grants mem 17)) (some (Scheduler.boot c.worker.after input grants mem 17)) := by
  simp only [Scheduler.boot,Machine.frame,←Banks.locals c.worker.body.layout.1,←Correspondence.Link.entrySlots_eq c.worker.body.layout.1]
  apply Paired.next (.root c.worker.member c.worker.body)
  exact ⟨Prior.begin_ typed.arity (Tags.publicFrame typed),.entry,rfl,by simp [Proc.slots,Scheduler.privateBanks,System.initial,typed.arity],rfl⟩

abbrev Moves (p q : Checked) (names : Names) (total : Nat) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (i : Nat)
    (a b : Context) (pc : Nat) (s t : Slots) (held : Standard.Local) (ls rs : Rows) (w : Scheduler.World) :=
  Paired p policy names total (Banks.tick p cfg policy i (state a pc s held ls w)) (Banks.tick q cfg policy i (state b pc t held rs w))

theorem Here.taken {op : Op} (ready : Here b pc) (site : b.code[pc]? = some (.step op y n))
    (fail : op.canTakeFailure) (ok : Bool) : Here b (if ok then y else n) :=
  ready.next site (by cases ok <;> simp [Instr.successors,Instr.edges,fail])

theorem Covered.taken (safe : Covered m pos y n) (ok : Bool) : m.covered (pos (if ok then y else n)) := by
  cases ok <;> first | exact safe.1 | exact safe.2

end Vive.Compiler.Optimization.Scheduled
