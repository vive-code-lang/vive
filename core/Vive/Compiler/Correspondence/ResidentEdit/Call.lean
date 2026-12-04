-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Trace

/-! Identify the first call following the wrapper's local preflight.
    Its actuals are the selected element and every forwarded state
    column. The same frame resumes with the handler's answer. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference Library

structure Call (b : Case) (p : Checked) (q : CheckedProc) where
  path : Trace b q (Given.entry q)
  name : String
  types : List Ty
  args : List Nat
  yes : Nat
  no : Nat
  handler : CheckedProc
  site : q.code[path.pc]? = some (.step (.call name types args []) yes no)
  found : Machine.findProc p name = .ok handler
  ordinary : handler.decl.nativeLeaf = none
  inputs : path.slots.gather args = b.invoke
  outputs : args.length ≤ b.answer.size
  memory : path.memory = 0

def call? (b : Case) (p : Checked) (q : CheckedProc) : Option (Call b p q) := do
  let trace ← enter b p q
  match at_ : q.code[trace.pc]? with
  | some (.step (.call name ts args []) y n) =>
    match h : Machine.findProc p name with
    | .ok handler =>
      if valid : handler.decl.nativeLeaf.isNone ∧ trace.slots.gather args = b.invoke ∧
          args.length ≤ b.answer.size ∧ trace.memory = 0 then
        return ⟨trace,name,ts,args,y,n,handler,at_,h,Option.isNone_iff_eq_none.mp valid.1,
          valid.2.1,valid.2.2.1,valid.2.2.2⟩
      none
    | _ => none
  | _ => none

namespace Call
variable (c : Call b p q)
def edge (ok : Bool) := if ok then c.yes else c.no
def output := c.path.slots.restore c.args b.answer
def paused (u : Given b) := u.point c.path.pc c.path.slots 0
def saved (u : Given b) := Provider.save ((c.paused u).frame q) c.args [] c.yes c.no
def resume (ok : Bool) (u : Given b) := u.point (c.edge ok) c.output 1

theorem before (u : Given b) : Direct q u.x.policy c.path.count (u.entry q) (c.paused u) := by
  simpa [c.memory,paused] using c.path.run u

theorem stable (u : Given b) (y : Answer) : c.paused {u with y} = c.paused u :=
  (c.before {u with y}).unique (c.before u)

theorem prepare (u : Given b) :
    prepareCall (c.paused u).slots c.args [] = .ok (some (u.x.arg b.n u.x.old,[])) := by
  have prep := (Adapter.Binding.whole (world b) c.path.slots c.args).prepare u
  change prepareCall _ _ _ = .ok (some (u.env.slots (c.path.slots.gather c.args),[])) at prep
  rw [c.inputs,u.invoke] at prep
  exact prep

variable {ret : Slots}

theorem restored (u : Given b) (pref : Prefix (u.y.args b.n) ret) :
    ParallelReturn.resumeCaller (c.saved u) tag ret = (c.resume tag u).frame q := by
  rw [←u.answer] at pref
  have same := (Adapter.Binding.whole (world b) c.path.slots c.args).resume u b.answer c.outputs ret pref
  change Machine.Frame.mk q (if tag then c.yes else c.no) _ = Machine.Frame.mk q (if tag then c.yes else c.no) _
  exact congrArg (Machine.Frame.mk q _) same

theorem receives (u : Given b) (y : Answer) (pref : Prefix (y.args b.n) ret) :
    ParallelReturn.resumeCaller (c.saved u) tag ret = (c.resume tag {u with y}).frame q := by
  have agreed : c.saved {u with y} = c.saved u := by simp [saved,c.stable]
  rw [←agreed]
  exact c.restored _ pref

def handlerRun (u : Given b) (oracle : Provider.Oracle σ) (host : σ) :=
  Provider.Execution p u.x.policy oracle (Machine.frame c.handler (u.x.arg b.n u.x.old)) [] u.x.mem host

theorem invokes (u : Given b) :
    Provider.Execution p u.x.policy oracle (Machine.frame q (u.x.args b.n)) stack u.x.mem host out m final ↔
      ∃ reply mid observed, c.handlerRun u oracle host reply mid observed ∧
        Provider.Continues p u.x.policy oracle (c.saved u) stack reply mid observed out m final := by
  have start := (c.before u).execution (g:=p) (oracle:=oracle) (ks:=stack) (host:=host) (result:=out) (memory_:=m) (final:=final)
  have handler := Provider.Execution.invoked (policy:=u.x.policy) (f:=(c.paused u).frame q) (oracle:=oracle)
    (m:=u.x.mem) (stack:=stack) (host:=host) (result:=out) (mem:=m) (final:=final) c.site (c.prepare u) c.found
  simp only [Provider.Invocation,c.ordinary] at handler
  exact start.trans handler

end Call
end Vive.Compiler.Correspondence.ResidentEdit
