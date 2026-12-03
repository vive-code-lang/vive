-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Local
import Vive.Compiler.Optimization.InlineAccess
import Vive.Compiler.Optimization.Segment
import Vive.Core.Reference.FrameOccupancy.Ready

/-! A summary describes the effect of a checked access on the formals.
Every invocation that can perform this access can follow an ordinary
finite execution to the same exit, public slots and memory. -/

namespace Vive.Compiler.Optimization.InlineAccess
open Core Reference Reference.Machine Visibility
variable {size : Nat}

def Summary (p : Checked) (proc : CheckedProc) (access : ExactAccess) :=
  ∀ {policy actual m out} (stack : List Continuation), actual.size = proc.decl.args.length →
    runOp policy (entrySlots proc actual) m (operation access) = .ok out →
    ∃ pc returned, proc.code[pc]? = some (.ret out.ok) ∧ PrefixEqual proc.decl.args.length returned out.slots ∧
      Segment p policy (frame proc actual) stack m ⟨proc,pc,returned⟩ stack out.mem

structure Helper (p : Checked) (proc : CheckedProc) where
  access : ExactAccess
  run : Summary p proc access

private theorem regular (access : ExactAccess) : ordinary (.step (operation access) y n) := by
  obtain ⟨_,_,fmt,payload⟩ := access
  cases payload <;> cases fmt <;> rfl

theorem advanceRegular (site : f.proc.code[f.pc]? = some (.step op y n)) (ord : ordinary (.step op y n))
    (raw : runOp policy f.slots m op = .ok out) :
    advance p policy f stack m = .ok (.next ⟨f.proc,if out.ok then y else n,out.slots⟩ stack out.mem) := by
  rw [performed site ord]
  simp only [perform,raw,Except.map]

private theorem direct (initial : proc.code[0]? = some (.step (operation a) y n))
    (yes : proc.code[y]? = some (.ret true)) (no : proc.code[n]? = some (.ret false)) : Summary p proc a := by
  intro policy actual m out stack _ done
  refine ⟨if out.ok then y else n,out.slots,?_,fun _ _ => rfl,?_⟩
  · cases out.ok <;> assumption
  · exact .cons (advanceRegular (f := frame proc actual) initial (regular a) done) .nil

/-- The proof summarizes the concrete instructions and return points
of the resolved helper in the source graph. -/
def helper? (p : Checked) (proc : CheckedProc) : Option (Helper p proc) := do
  match h : (proc.code[0]? : Option Instr) with
  | some (.step op yes no) =>
    let a ← describe op
    if ret : proc.code[yes]? = some (.ret true) ∧ proc.code[no]? = some (.ret false) then
      return ⟨a,direct (by rw [a.property]; exact h) ret.1 ret.2⟩
    none
  | _ => none

structure Expansion (p : Checked) (name : String) (args : List Nat) (size : Nat) where
  proc : CheckedProc
  local_ : proc.decl.nativeLeaf = none
  resolved : p.findProc? name = some proc
  count : args.length = proc.decl.args.length
  helper : Helper p proc
  action : Op
  mapped : helper.access.apply args = some action
  output : publishable helper.access args size

private def expandWith? (p : Checked) (lookup : (proc : CheckedProc) → Option (Helper p proc))
    (name : String) (args : List Nat) (size : Nat) : Option (Expansion p name args size) := do
  match hit : p.findProc? name with
  | none => none
  | some proc =>
    if has : proc.decl.nativeLeaf.isNone ∧ args.length = proc.decl.args.length then
      let helper ← lookup proc
      match chosen : helper.access.apply args with
      | some op =>
        if valid : publishable helper.access args size then return ⟨proc,Option.isNone_iff_eq_none.mp has.1,hit,has.2,helper,op,chosen,valid⟩
        none
      | none => none
    else none

private theorem restored (eq : PrefixEqual args.length s t) : restoreArgs parked args s = restoreArgs parked args t := by
  have id (s : Slots) : project (fun _ => true) (fun _ => none) s = s := by
    apply Array.ext_getElem?
    exact fun _ => Visibility.get rfl
  simpa only [id] using (Visibility.restore (edit := fun _ => none) (m := fun _ => true) (saved := parked)
    (fun _ _ => rfl) eq)

private def waiting (f : Frame) (args : List Nat) (yes no : Nat) : Continuation :=
  ⟨{f with slots := moveArgs f.slots args},args,[],yes,no⟩

private theorem opened (w : Expansion p name args size) (site : f.proc.code[f.pc]? = some (.step (.call name [] args []) y n)) :
    advance p policy f stack m = .ok (.next (frame w.proc (Transport.actuals f.slots args)) (waiting f args y n :: stack) m) := by
  have found : findProc p name = .ok w.proc := by simp only [findProc,w.resolved]
  simp [advance,site,Transport.prepared,found,w.local_,waiting,bind,Except.bind,pure,Except.pure]

private theorem closed (site : proc.code[pc]? = some (.ret ok)) :
    advance p policy ⟨proc,pc,returned⟩ (waiting f args y n :: stack) m =
      .ok (.next ⟨f.proc,if ok then y else n,restoreArgs (moveArgs f.slots args) args returned⟩ stack m) := by
  simp only [advance,site,waiting,pure,Except.pure]
  rfl

/-- The leading call step is explicit. The remaining deterministic
sequence can be skipped in the target or inserted back into the source. -/
theorem Expansion.expand (w : Expansion p name args size) (current : f.slots.size = size)
    (site : f.proc.code[f.pc]? = some (.step (.call name [] args []) y n))
    (raw : runOp policy f.slots m w.action = .ok out) :
    ∃ entered rest, advance p policy f stack m = .ok (.next entered rest m) ∧
      Segment p policy entered rest m ⟨f.proc,if out.ok then y else n,out.slots⟩ stack out.mem := by
  let k := waiting f args y n
  let inp := Transport.actuals f.slots args
  have params : inp.size = w.proc.decl.args.length := by simpa [inp,Transport.actuals] using w.count
  obtain ⟨post,run,result⟩ := InlineAccess.apply (Transport.entry f.slots args w.proc) w.mapped (by rw [current]; exact w.output) raw
  obtain ⟨pc,returned,ret,eq,trace⟩ := w.helper.run (k::stack) params run
  refine ⟨_,_,opened w site,trace.append (.cons ?_ .nil)⟩
  have same : PrefixEqual args.length returned post.slots := by simpa [w.count] using eq
  dsimp only [k]
  rw [closed (f := f) (args := args) (y := y) (n := n) ret,restored same,result.slots,result.exit,result.memory]

/-- Forwarding through another internal helper composes two transports. -/
private theorem Expansion.wrapper (w : Expansion p name args q.decl.slots.length)
    (site : q.code[0]? = some (.step (.call name [] args []) y n))
    (mapped : operation a = w.action)
    (yes : q.code[y]? = some (.ret true)) (no : q.code[n]? = some (.ret false)) : Summary p q a := by
  intro policy actual m out stack arity done
  have size : (frame q actual).slots.size = q.decl.slots.length := by simp [frame,entrySlots,Proc.slots,arity]
  rw [mapped] at done
  obtain ⟨_,_,first,rest⟩ := w.expand (f := frame q actual) (stack := stack) size site done
  refine ⟨if out.ok then y else n,out.slots,?_,fun _ _ => rfl,.cons first rest⟩
  cases out.ok <;> assumption

private def summarize (p : Checked) : Nat → (proc : CheckedProc) → Option (Helper p proc)
  | 0,_ => none
  | depth+1,proc => do
    if let some direct := helper? p proc then return direct
    match site : (proc.code[0]? : Option Instr) with
    | some (.step (.call name [] args []) y n) =>
      if ends : proc.code[y]? = some (.ret true) ∧ proc.code[n]? = some (.ret false) then
        let w ← expandWith? p (summarize p depth) name args proc.decl.slots.length
        let action ← describe w.action
        return ⟨action,w.wrapper site action.property ends.1 ends.2⟩
      none
    | _ => none

def expand? (p : Checked) (name : String) (args : List Nat) (size : Nat) : Option (Expansion p name args size) :=
  expandWith? p (summarize p p.procs.length) name args size

end Vive.Compiler.Optimization.InlineAccess
