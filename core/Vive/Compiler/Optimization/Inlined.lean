-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Staging
import Vive.Core.Reference.FrameOccupancy.Ready

/-! Recover the access performed by an internal call and carry its
callee's result back to the complete caller frame. -/

namespace Vive.Compiler.Optimization.InlineAccess
open Core Reference Reference.Machine Visibility
variable {size : Nat}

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
  have len : (entrySlots w.proc inp).size = w.proc.decl.slots.length := by simp [entrySlots,Proc.slots,params]
  obtain ⟨pc,returned,ret,eq,trace⟩ := w.helper.run (k::stack) len run
  refine ⟨_,_,opened w site,trace.append (.cons ?_ .nil)⟩
  have same : PrefixEqual args.length returned post.slots := by simpa [w.count] using eq
  dsimp only [k]
  rw [closed (f := f) (args := args) (y := y) (n := n) ret,restored same,result.slots,result.exit,result.memory]

/-- Forwarding through another internal helper composes two transports. -/
private theorem Expansion.wrapper (w : Expansion p name args q.decl.slots.length)
    (site : q.code[pc]? = some (.step (.call name [] args []) y n))
    (mapped : operation a = w.action)
    (yes : q.code[y]? = some (.ret true)) (no : q.code[n]? = some (.ret false)) : Summary p q a pc := by
  intro policy slots m out stack size done
  rw [mapped] at done
  obtain ⟨_,_,first,rest⟩ := w.expand (f := ⟨q,pc,slots⟩) (stack := stack) size site done
  refine ⟨if out.ok then y else n,out.slots,?_,fun _ _ => rfl,.cons first rest⟩
  cases out.ok <;> assumption

private def scan (p : Checked) (nested : (q : CheckedProc) → Option (Helper p q))
    (proc : CheckedProc) : Nat → (pc : Nat) → Option (Helper p proc pc)
  | 0,_ => none
  | steps+1,pc => do
    match site : (proc.code[pc]? : Option Instr) with
    | some (.jump y) =>
      let next ← scan p nested proc steps y
      return throughJump next site
    | some (.step (.set _ _) y _) =>
      let next ← scan p nested proc steps y
      throughCopy next site
    | some (.step (.call name [] args []) y n) =>
      if ends : proc.code[y]? = some (.ret true) ∧ proc.code[n]? = some (.ret false) then
        let w ← expandWith? p nested name args proc.decl.slots.length
        let action ← describe w.action
        return ⟨action,w.wrapper site action.property ends.1 ends.2⟩
      none
    | some (.step op y n) =>
      let a ← describe op
      atAccess? (y := y) (n := n) a (by rw [a.property]; exact site)
    | _ => none

private def summarize (p : Checked) : Nat → (proc : CheckedProc) → Option (Helper p proc)
  | 0,_ => none
  | depth+1,proc => scan p (summarize p depth) proc proc.code.size 0

/-- The recognized helpers are acyclic. An internal forwarding chain
crosses each procedure at most once, and each copy path at most once per PC. -/
def helper? (p : Checked) := summarize p p.procs.length

def expand? (p : Checked) (name : String) (args : List Nat) (size : Nat) : Option (Expansion p name args size) :=
  expandWith? p (helper? p) name args size

end Vive.Compiler.Optimization.InlineAccess
