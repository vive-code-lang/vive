-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Reply

/-! A source-library dialogue records the ordered requests made by a
    wrapper and the exact origin of every returned value. Calls can be
    selected library bindings or native provider entries. An answer
    supplies a new frame of names for the subsequent requests. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (Stop findProc)

/-- A storage instruction observed at its value boundary. The
    canonical frame holds its sole input and result in slot zero. -/
inductive Primitive
  | length | initialize | prepare | finish
  deriving Repr, DecidableEq

def Primitive.code : Primitive → Op
  | .length => .len 0 0
  | .initialize => .sinit 0 (.reg 0)
  | .prepare => .destination (.prepare 0 (.reg 0))
  | .finish => .destination (.finish 0 0)

inductive Target
  | primitive (op : Primitive)
  | procedure (name : String)
  | external (symbol : String)
  deriving DecidableEq, Repr

def target (name : String) (callee : CheckedProc) : Target :=
  match callee.decl.nativeLeaf with
  | some (.external symbol) => .external symbol
  | _ => .procedure name

@[inline] def Target.providedBy (dst : Target) (q : CheckedProc) : Bool :=
  match dst, q.decl.nativeLeaf with
  | .external wanted, some (.external symbol) => symbol == wanted
  | _, _ => false

structure Condition where
  test : IR.Cmp
  lhs : Adapter.Number Scalar
  rhs : Adapter.Number Scalar
  deriving DecidableEq

def Condition.holds (c : Condition) (e : Env) :=
  c.test.eval ((world e).number c.lhs) ((world e).number c.rhs)

inductive Script
  | done (tag : Bool) (values : Cells)
  | branch (test : Condition) (yes no : Script)
  | call (name : Target) (args : Cells) (replies : Replies) (yes no : Script)
  deriving DecidableEq

def Target.invoke (dst : Target) (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (before : Memory) (host : σ) (result : Stop) (m : Memory) (next : σ) : Prop :=
  match dst with
  | .primitive op =>
    ∃ out, runOp policy args before op.code = .ok out ∧
      result = .returned out.ok out.slots ∧ m = out.mem ∧ next = host
  | .procedure name =>
    ∃ callee, findProc p name = .ok callee ∧
      Provider.Invocation p policy oracle callee args before host result m next
  | .external symbol =>
    ∃ out, oracle (.external symbol) args before host out next ∧
      result = .returned out.ok out.slots ∧ m = out.mem

def Invoked (p : Checked) (oracle : Provider.Oracle σ) (e : Env) (host : σ)
    (dst : Target) (args : Cells) (result : Stop) (m : Memory) (next : σ) : Prop :=
  dst.invoke p e.policy oracle (e.slots args) e.mem host result m next

theorem invoke_at (found : findProc p name = .ok callee) :
    (target name callee).invoke p policy oracle args before host result m next ↔
      Provider.Invocation p policy oracle callee args before host result m next := by
  unfold target
  split
  · rename_i sym ext; simp [Target.invoke,Provider.Invocation,ext]
  · simp [Target.invoke,found]

theorem invoked_at (found : findProc p name = .ok callee) :
    Invoked p oracle e host (target name callee) args result m next ↔
      Provider.Invocation p e.policy oracle callee (e.slots args) e.mem host result m next := invoke_at found

/-- The reply obligations concern invocations made with the actual
    preceding inputs and host state. The predicate also holds for a
    provider that remains pending forever at a selected call. -/
def Supplied (p : Checked) (oracle : Provider.Oracle σ) : Script → Env → σ → Prop
  | .done .., _, _ => True
  | .branch c y n, e, h => if c.holds e then Supplied p oracle y e h else Supplied p oracle n e h
  | .call name args replies yes no, e, host =>
    ∀ stop mem next, Invoked p oracle e host name args stop mem next →
      ∃ ok slots, stop = .returned ok slots ∧ (replies.on ok).holds (e.slots args) slots ∧
        (if ok then Supplied p oracle yes (e.bind slots mem) next else Supplied p oracle no (e.bind slots mem) next)

structure Exchange where
  name : Target
  inputs : Slots
  ok : Bool
  outputs : Slots

/-- Each request in the trace has a real provider or interpreted call.
    It consumes the previous call's resulting memory and host state. -/
inductive Trace (p : Checked) (oracle : Provider.Oracle σ) :
    Script → Env → σ → List Exchange → Stop → Memory → σ → Prop
  | done : Trace p oracle (.done ok values) e host [] (.returned ok (e.slots values)) e.mem host
  | branch {c : Condition} (rest : Trace p oracle (if c.holds e then yes else no) e host xs stop mem final) :
      Trace p oracle (.branch c yes no) e host xs stop mem final
  | call (used : Invoked p oracle e host name args (.returned ok slots) mem next)
      (valid : (replies.on ok).holds (e.slots args) slots)
      (rest : Trace p oracle (if ok then yes else no) (e.bind slots mem) next xs stop final last) :
      Trace p oracle (.call name args replies yes no) e host
        (⟨name,e.slots args,ok,slots⟩::xs) stop final last

def Runs (p : Checked) (oracle : Provider.Oracle σ) (script : Script) (e : Env) (host : σ)
    (stop : Stop) (mem : Memory) (final : σ) :=
  ∃ trace, Trace p oracle script e host trace stop mem final

theorem Runs.done : Runs p oracle (.done ok values) e host stop mem final ↔
    stop = .returned ok (e.slots values) ∧ mem = e.mem ∧ final = host := by
  constructor
  · rintro ⟨_,run⟩; cases run; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨_,.done⟩

theorem Trace.selected (t : Trace p oracle (.branch c y n) e host xs stop mem final) :
    Trace p oracle (if c.holds e then y else n) e host xs stop mem final := by
  cases t; assumption

theorem Runs.branch : Runs p oracle (.branch c y n) e host stop mem final ↔
    Runs p oracle (if c.holds e then y else n) e host stop mem final :=
  ⟨fun ⟨_,h⟩ => ⟨_,h.selected⟩,fun ⟨_,h⟩ => ⟨_,.branch h⟩⟩

theorem Runs.call : Runs p oracle (.call name args replies yes no) e host stop mem final ↔
    ∃ ok slots mid next, Invoked p oracle e host name args (.returned ok slots) mid next ∧
      (replies.on ok).holds (e.slots args) slots ∧
      Runs p oracle (if ok then yes else no) (e.bind slots mid) next stop mem final := by
  constructor
  · rintro ⟨_,run⟩; cases run with
    | call used valid rest => exact ⟨_,_,_,_,used,valid,_,rest⟩
  · rintro ⟨_,_,_,_,used,h,_,rest⟩; exact ⟨_,.call used h rest⟩

theorem Trace.ordinary (trace : Trace p oracle script e host xs out mem final) :
    ∃ tag slots, out = .returned tag slots := by
  induction trace with
  | done => exact ⟨_,_,rfl⟩
  | branch _ ih | call _ _ _ ih => exact ih

theorem Trace.exchange (t : Trace p oracle (.call name args r yes no) e host xs stop mem final) :
    ∃ ok slots m k tail,
      xs = ⟨name,e.slots args,ok,slots⟩ :: tail ∧ (r.on ok).holds (e.slots args) slots ∧
        Trace p oracle (if ok then yes else no) (e.bind slots m) k tail stop mem final := by
  cases t with | call _ valid rest => exact ⟨_,_,_,_,_,rfl,valid,rest⟩

theorem Trace.finished (t : Trace p oracle (.done ok values) e host xs stop mem final) :
    xs = [] ∧ stop = .returned ok (e.slots values) := by cases t; exact ⟨rfl,rfl⟩

end Vive.Core.Reference.Library.Dialogue
