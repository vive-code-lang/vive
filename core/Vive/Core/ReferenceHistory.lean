import Vive.Core.Reference.Primitive.Frame
import Vive.Core.CallArity
import Vive.Core.Reference.Provider.Scheduled
import Vive.Analysis.Flow.Graph
import Vive.Core.Reference.InstructionStep

/-! Execution histories and frame sizes for the reference machine. -/
namespace Vive.Core
open Reference Reference.Machine

namespace Reference

/-- A call path records the actual callee instructions up to an ordinary
    return, before restoring the caller. A fault has no caller successor. -/
inductive History (p : Checked) (policy : RunPolicy) :
    CheckedProc → Slots → Nat → Slots → Prop where
  | entry : History p policy proc s 0 s
  | jump (prior : History p policy proc start pc s)
      (instr : proc.code[pc]? = some (.jump dst)) : History p policy proc start dst s
  | op (prior : History p policy proc start pc s) (instr : proc.code[pc]? = some (.step op yes no))
      (raw : runOp policy s m op = .ok out) :
      History p policy proc start (if out.ok then yes else no) out.slots
  | windowRefused (prior : History p policy proc start pc s)
      (instr : proc.code[pc]? = some (.step (.call name types args (w :: ws)) yes no))
      (refused : prepareCall s args (w :: ws) = .ok none) : History p policy proc start no s
  | call (prior : History p policy proc start pc s) (instr : proc.code[pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall s args windows = .ok (some (values,parents)))
      (found : p.procs.find? (·.decl.name == name) = some callee)
      (body : History p policy callee (entrySlots callee values) ret returned)
      (exitAt : callee.code[ret]? = some (.ret ok)) :
      History p policy proc start (if ok then yes else no) (restoreArgs (moveArgs s args) args (restoreParents parents returned))

/-- Intraprocedural observations of the actual value machine. A returning call
    can supply any callee slots on either exit. The restoration is exactly the
    reference interpreter's ordered writes into the saved frame. A failed
    window preflight leaves the whole frame untouched; a fault unwinds it. -/
inductive RawStep (proc : CheckedProc) (policy : RunPolicy) : Nat → Slots → Nat → Slots → Prop where
  | jump (atPC : proc.code[pc]? = some (.jump dst)) : RawStep proc policy pc s dst s
  | op (atPC : proc.code[pc]? = some (.step instr yes no))
      (executed : runOp policy s m instr = .ok out) :
      RawStep proc policy pc s (if out.ok then yes else no) out.slots
  | scheduled {pc : Nat} {s : Slots} {instr : Op} {yes no : Nat} {ok : Bool} {t : Slots}
      (atPC : proc.code[pc]? = some (.step instr yes no)) (observed : Provider.Observed proc.decl instr s ok t) :
      RawStep proc policy pc s (if ok then yes else no) t
  | denied {pc : Nat} {s : Slots} {instr : Op} {yes no : Nat} (atPC : proc.code[pc]? = some (.step instr yes no)) (why : MayDeny instr) :
      RawStep proc policy pc s no s
  | windowRefused (atPC : proc.code[pc]? = some (.step (.call name types args (w :: ws)) yes no)) :
      RawStep proc policy pc s no s
  | call (atPC : proc.code[pc]? = some (.step (.call name types args windows) yes no))
      (ok : Bool) (returned : Slots) :
      RawStep proc policy pc s (if ok then yes else no) (restoreArgs (moveArgs s args) args returned)

theorem History.toRaw (path : History p policy proc start pc s) :
    Analysis.Visit (RawStep proc policy) start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ atPC prior => exact .next prior (.jump atPC)
  | op _ atPC raw prior => exact .next prior (.op atPC raw)
  | windowRefused _ atPC _ prior => exact .next prior (.windowRefused atPC)
  | call _ atPC _ _ _ _ prior _ => exact .next prior (.call atPC _ _)

end Reference

inductive Reference.SavedPath (p : Checked) (policy : RunPolicy) (root : CheckedProc) (initial : Slots) :
    CheckedProc → Slots → List Continuation → Prop where
  | root : SavedPath p policy root initial root initial []
  | push (outer : SavedPath p policy root initial proc start stack)
      (prior : History p policy proc start pc s) (instr : proc.code[pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall s args windows = .ok (some (values,parents)))
      (found : p.procs.find? (·.decl.name == name) = some callee) :
      SavedPath p policy root initial callee (entrySlots callee values)
        (⟨⟨proc,pc,moveArgs s args⟩,args,parents,yes,no⟩ :: stack)

def Reference.Current (p : Checked) (policy : RunPolicy) (root : CheckedProc) (initial : Slots)
    (f : Frame) (stack : List Continuation) :=
  ∃ start, SavedPath p policy root initial f.proc start stack ∧ History p policy f.proc start f.pc f.slots

def Reference.validNext (p : Checked) (policy : RunPolicy) (root : CheckedProc) (initial : Slots) : Next → Prop
  | .next f stack _ => Current p policy root initial f stack
  | .stop (.returned ok slots) _ => ∃ pc, History p policy root initial pc slots ∧ root.code[pc]? = some (.ret ok)
  | .stop (.fault _) _ => True

theorem Reference.advance_valid (current : Current p policy root initial f stack)
    (stepped : advance p policy f stack mem = .ok next) : validNext p policy root initial next := by
  obtain ⟨start,saved,prior⟩ := current
  cases InstructionStep.observed stepped with
  | fault _ => trivial
  | jump site => exact ⟨_,saved,History.jump prior site⟩
  | op site ran => exact ⟨_,saved,History.op prior site ran⟩
  | refused site refused => exact ⟨_,saved,History.windowRefused prior site refused⟩
  | call site prepared found _ => exact ⟨_,SavedPath.push saved prior site prepared found,History.entry⟩
  | ret site =>
    cases saved with
    | root => exact ⟨_,prior,site⟩
    | push outer previous call prepared found => exact ⟨_,outer,History.call previous call prepared found prior site⟩

private inductive Prefix (p : Checked) (policy : RunPolicy) (root : CheckedProc) (args : Slots) (initial : Memory) :
    Frame → List Continuation → Memory → Prop where
  | entry : Prefix p policy root args initial (frame root args) [] initial
  | step (prior : Prefix p policy root args initial f stack m)
      (actual : advance p policy f stack m = .ok (.next g rest final)) : Prefix p policy root args initial g rest final

private theorem Prefix.current (reach : Prefix p policy root args initial f stack m) :
    Current p policy root (entrySlots root args) f stack := by
  induction reach with
  | entry => exact ⟨_,SavedPath.root,History.entry⟩
  | step _ actual prior => exact advance_valid prior actual

/-- Reachability uses the exact successor of the fuel-bounded interpreter.
    A prefix is observable even if a later instruction faults or fuel expires. -/
def Reference.Reachable (p : Checked) (policy : RunPolicy) (root : CheckedProc) (args : Slots)
    (initial : Memory) (proc : CheckedProc) (pc : Nat) (s : Slots) :=
  ∃ stack m, Prefix p policy root args initial ⟨proc,pc,s⟩ stack m

theorem Reference.Reachable.calls (reach : Reachable p policy root args initial proc pc s) :
    ∃ start stack, SavedPath p policy root (entrySlots root args) proc start stack ∧
      History p policy proc start pc s := by
  obtain ⟨stack,_,run⟩ := reach
  obtain ⟨start,parents,body⟩ := run.current
  exact ⟨start,stack,parents,body⟩

theorem Reference.Reachable.history (reach : Reachable p policy root args initial proc pc s) :
    ∃ start, History p policy proc start pc s := by
  obtain ⟨_,_,reached⟩ := reach
  obtain ⟨start,_,visit⟩ := reached.current
  exact ⟨start,visit⟩

private theorem exec_history (fuel : Nat) : ∀ {f stack mem ok slots final},
    Current p policy root initial f stack → exec p policy fuel f stack mem = .ok (.returned ok slots,final) →
    ∃ pc, History p policy root initial pc slots ∧ root.code[pc]? = some (.ret ok) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ done; simp [exec,throw] at done
  | succ fuel ih =>
    intro f stack mem ok slots final current done
    cases h : advance p policy f stack mem with
    | error => simp [exec,h,bind,Except.bind] at done
    | ok outcome =>
      have valid := advance_valid current h
      cases outcome with
      | next g rest m => exact ih valid (by simpa [exec,h,bind,Except.bind] using done)
      | stop reason m =>
        cases reason with
        | fault => simp [exec,h,bind,Except.bind,pure,Except.pure] at done
        | returned answer returned =>
          simp [exec,h,bind,Except.bind,pure,Except.pure] at done
          obtain ⟨⟨rfl,rfl⟩,_⟩ := done
          exact valid

theorem Reference.history_of_exec
    (done : exec p policy fuel (frame proc args) [] mem = .ok (.returned ok slots,after)) :
    ∃ pc, History p policy proc (entrySlots proc args) pc slots ∧ proc.code[pc]? = some (.ret ok) :=
  exec_history fuel ⟨_,SavedPath.root,History.entry⟩ done

theorem Reference.RawStep.size (path : Analysis.Visit (RawStep proc policy) start pc s) :
    s.size = start.size := by
  induction path with
  | entry => rfl
  | next _ edge prior =>
    cases edge with
    | jump | windowRefused | denied => exact prior
    | op _ ran => exact (run_size ran).trans prior
    | scheduled _ event => exact event.size.trans prior
    | call => simpa [restoreArgs_size,moveArgs_size] using prior

theorem Reference.History.frame_size (path : History p policy proc start pc s) : s.size = start.size :=
  RawStep.size path.toRaw

theorem Reference.SavedPath.inProgram {root : CheckedProc} (saved : SavedPath p policy root initial proc start stack)
    (rootMember : root ∈ p.procs) : proc ∈ p.procs := by
  cases saved with
  | root => exact rootMember
  | push _ _ _ _ found => exact List.mem_of_find?_eq_some found

/-- Each ordinary call to this worker has the declared argument count. -/
theorem Reference.arity_at_call {p : Checked} {caller target : CheckedProc} {pc : Nat}
    (arity : incomingArity p target) (member : caller ∈ p.procs)
    (site : caller.code[pc]? = some (.step (.call name types args ws) yes no))
    (named : target.decl.name = name) : args.length = target.decl.args.length := by
  have checked := Array.all_eq_true'.mp (List.all_eq_true.mp arity _ member) _ (Array.mem_of_getElem? site)
  simpa [acceptsArity,named] using checked

private theorem Reference.SavedPath.entrySize {root : CheckedProc} (saved : SavedPath p policy root initial proc start stack)
    (rootMember : root ∈ p.procs) (rootShape : initial.size = root.decl.slots.length)
    (arity : incomingArity p proc = true) : start.size = proc.decl.slots.length := by
  cases saved with
  | root => exact rootShape
  | push outer _ atPC prepared resolved =>
    have hit := List.find?_some resolved
    have named : proc.decl.name = _ := beq_iff_eq.mp hit
    have checked := arity_at_call arity (outer.inProgram rootMember) atPC named
    simp [Reference.entrySlots,Proc.slots,prepare_size prepared,checked]

/-- Correctly sized root arguments and the checked incoming call arities
    establish the frame size on every interpreter prefix. -/
theorem Reference.Reachable.frame_size (reach : Reachable p policy root args initial proc pc s)
    (rootMember : root ∈ p.procs) (rootShape : args.size = root.decl.args.length)
    (arity : incomingArity p proc = true) : s.size = proc.decl.slots.length := by
  obtain ⟨_,_,reached⟩ := reach
  obtain ⟨_,saved,visit⟩ := reached.current
  exact visit.frame_size.trans (saved.entrySize rootMember (by simp [entrySlots,Proc.slots,rootShape]) arity)

/-- A reachable frame starts with its actual call arguments followed by vacant
    locals. This exposes entry occupancy as well as the full execution history. -/
theorem Reference.Reachable.entry_history (reach : Reachable p policy root args initial proc pc s)
    (rootMember : root ∈ p.procs) (rootShape : args.size = root.decl.args.length)
    (arity : incomingArity p proc = true) :
    ∃ argv, argv.size = proc.decl.args.length ∧ History p policy proc (entrySlots proc argv) pc s := by
  obtain ⟨_,_,reached⟩ := reach
  obtain ⟨_,saved,visit⟩ := reached.current
  have size := saved.entrySize rootMember (by simp [entrySlots,Proc.slots,rootShape]) arity
  cases saved with
  | root => exact ⟨args,rootShape,visit⟩
  | push => exact ⟨_,by simpa [entrySlots,Proc.slots] using size,visit⟩

end Vive.Core
