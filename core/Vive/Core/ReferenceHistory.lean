import Vive.Analysis.Flow
import Vive.Core.Reference.Machine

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
  cases found : f.proc.code[f.pc]? with
  | none => simp [advance,found,throw] at stepped
  | some instr =>
    cases instr with
    | fault =>
      simp [advance,found,pure,Except.pure] at stepped
      subst next
      trivial
    | jump dst =>
      simp [advance,found,pure,Except.pure] at stepped
      subst next
      exact ⟨_,saved,History.jump prior found⟩
    | ret ok =>
      cases saved with
      | root =>
        simp [advance,found,pure,Except.pure] at stepped
        subst next
        exact ⟨_,prior,found⟩
      | push outer before call prepared resolved =>
        simp [advance,found,pure,Except.pure] at stepped
        subst next
        exact ⟨_,outer,History.call before call prepared resolved prior found⟩
    | step op yes no =>
      have ordinary : (do
            let out ← runOp policy f.slots mem op
            pure (Next.next {f with pc := if out.ok then yes else no, slots := out.slots} stack out.mem)) =
              .ok next → validNext p policy root initial next := by
        intro ran
        obtain ⟨out,raw,done⟩ := Result.bind_ok ran
        cases done
        exact ⟨_,saved,History.op prior found raw⟩
      cases op <;> try exact ordinary (by simpa [advance,found] using stepped)
      case call name types args windows =>
        cases prepared : prepareCall f.slots args windows with
        | error => simp [advance,found,prepared,bind,Except.bind] at stepped
        | ok result =>
          cases result with
          | none =>
            simp [advance,found,prepared,bind,Except.bind,pure,Except.pure] at stepped
            subst next
            cases windows with
            | nil => simp [prepare_empty] at prepared
            | cons w ws => exact ⟨_,saved,History.windowRefused prior found prepared⟩
          | some pair =>
            obtain ⟨values,parents⟩ := pair
            cases resolved : p.procs.find? (·.decl.name == name) with
            | none => simp [advance,found,prepared,findProc,resolved,bind,Except.bind,throw] at stepped
            | some callee =>
              by_cases foreign : callee.decl.nativeLeaf.isSome
              · simp [advance,found,prepared,findProc,resolved,foreign,bind,Except.bind,throw] at stepped
              · simp [advance,found,prepared,findProc,resolved,foreign,bind,Except.bind,pure,Except.pure] at stepped
                subst next
                exact ⟨_,SavedPath.push saved prior found prepared resolved,History.entry⟩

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

theorem Reference.History.frame_size (path : History p policy proc start pc s) : s.size = start.size := by
  induction path with
  | entry => rfl
  | jump _ _ prior | windowRefused _ _ _ prior => exact prior
  | op _ _ raw prior => exact (run_size raw).trans prior
  | call _ _ _ _ _ _ prior _ => simpa only [restoreArgs_size,moveArgs_size] using prior

/-- Check the argument count of every ordinary call into a selected caller. -/
def Reference.incomingArity (p : Checked) (target : CheckedProc) :=
  p.procs.all fun proc => proc.code.all fun
    | .step (.call name _ args _) .. => name != target.decl.name || args.length == target.decl.args.length
    | _ => true

theorem Reference.SavedPath.inProgram {root : CheckedProc} (saved : SavedPath p policy root initial proc start stack)
    (rootMember : root ∈ p.procs) : proc ∈ p.procs := by
  cases saved with
  | root => exact rootMember
  | push _ _ _ _ found => exact List.mem_of_find?_eq_some found

private theorem Reference.SavedPath.entrySize {root : CheckedProc} (saved : SavedPath p policy root initial proc start stack)
    (rootMember : root ∈ p.procs) (rootShape : initial.size = root.decl.slots.length)
    (arity : incomingArity p proc = true) : start.size = proc.decl.slots.length := by
  cases saved with
  | root => exact rootShape
  | push outer _ atPC prepared resolved =>
    obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
    have checked := Array.all_eq_true.mp (List.all_eq_true.mp arity _ (outer.inProgram rootMember)) _ bound
    have hit := List.find?_some resolved
    have named : proc.decl.name = _ := beq_iff_eq.mp hit
    simp [same,named] at checked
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
