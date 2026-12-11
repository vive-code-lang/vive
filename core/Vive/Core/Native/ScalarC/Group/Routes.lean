-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.DefinitionIndex
import Vive.C.Scalar.Invocation
import Vive.Core.Native.ScalarC.Image
import Vive.Core.Typing.Rules
import Vive.Core.Optimize.ResultTables
import Vive.Core.Native.Transfers.Retention

/-!
# Frame and argument checks for a group of emitted scalar workers

Each source procedure matches the definition selected by the actual
C call symbol. Every value argument loads a live slot, every pointer
names the intended writable cell and the references are distinct.
The caller regains each input passed by value because its callee
provably retains that parameter through all possible nested calls.
-/
namespace Vive.Core.Native.ScalarC.Group
open Reference
open Vive.C.Scalar

abbrev Key := String × String

abbrev Entry (q : CheckedProc) (w : Worker) (pcs : List Nat) :=
  Typing.body q ∧ Workers.Signature q w ∧ VacantLocals q q.decl.locals.length ∧
    (∀ s ∈ q.decl.locals, s.live = false) ∧ w.entry = C.label 0 ∧ 0 ∈ pcs

structure Member (p : Checked) (texts : List String) where
  key : Key
  proc : CheckedProc
  source : p.findProc? key.1 = some proc
  definition : Definition texts key.2
  resolved : Worker.resolve texts key.2 = some definition.worker
  pcs : List Nat
  entry : Entry proc definition.worker pcs
  resultTables : Thunk (ResultTables.Index proc)

abbrev Member.worker (f : Member p texts) := f.definition.worker

def member (p : Checked) (texts : List String) (key : Key)
    (index : Worker.Index texts := DefinitionIndex.prepare Parser.parseWorker texts) : Result (Member p texts) :=
  match src : p.findProc? key.1, Worker.locateIndexed index key.2 with
  | some q,some ⟨d,dst⟩ =>
    let pcs := Workers.positions q d.worker
    if h : Entry q d.worker pcs then .ok ⟨key,q,src,d,dst,pcs,h,Thunk.mk fun _ => ResultTables.plan q⟩
    else .error s!"{key.1}: unsupported scalar frame"
  | none,_ => .error s!"{key.1}: missing source worker"
  | _,none => .error s!"{key.1}: cannot read C worker {key.2}"

def info (notes : Typing.Notes) (q : CheckedProc) (pc : Nat) :=
  (notes.point q.decl.name pc).getD default

def returns (f : Member p texts) (ok : Bool) :=
  f.pcs.any fun pc => match f.proc.code[pc]? with
    | some (.ret flag) => flag == ok
    | _ => false

def after (ok : Bool) (yes no : Nat) := if ok then yes else no

structure Bridge (p : Checked) (texts : List String) where
  caller : Member p texts
  pc : Nat
  callee : Member p texts
  args : List Nat
  site : Invocation
  yes : Nat
  no : Nat

variable {p : Checked} {texts : List String}
namespace Bridge

def resumes (b : Bridge p texts) (ok : Bool) := after ok b.yes b.no
def mask (b : Bridge p texts) (notes : Typing.Notes) (pc : Nat) := (info notes b.caller.proc pc).frame

abbrev Binding (b : Bridge p texts) (notes : Typing.Notes) (claims : List Transfers.Formal)
    (i j : Nat) (parent child : Variable) (slot : Slot) :=
  parent.ty = child.ty ∧ b.site.args[j]? = some ⟨parent.place, child.pointer⟩ ∧
  ((slot.live || !child.pointer) → Typing.Holds (b.mask notes b.pc) i true) ∧
  (child.pointer = false → (b.callee.key.1,j) ∈ claims) ∧
  b.site.referent b.caller.worker.address (b.caller.worker.address parent.place) =
    (if child.pointer then some j else none)

def Route (b : Bridge p texts) (notes : Typing.Notes) (claims : List Transfers.Formal) (i j : Nat) : Prop :=
  match Workers.binding b.caller.worker i, b.callee.worker.params[j]?, b.callee.proc.decl.args[j]? with
  | some parent,some child,some slot => b.Binding notes claims i j parent child slot
  | _,_,_ => False

instance (b : Bridge p texts) : Decidable (b.Route notes claims i j) := by
  unfold Route
  split <;> infer_instance

/-- The first argument referring to a given caller object. The witness
    records equivalence to the original scan, including its first-match
    semantics when pointer arguments repeat. -/
private structure References (b : Bridge p texts) where
  read : Place → Option Nat
  agrees : ∀ place, read place = b.site.referent b.caller.worker.address (b.caller.worker.address place)

private def references (b : Bridge p texts) : References b :=
  let places := b.caller.worker.vars.map Variable.place
  let cell := fun (arg : Actual) => if arg.pointer then some (places.idxOf arg.place) else none
  let targets := b.site.args.map cell
  ⟨fun place =>
      let sought := some (places.idxOf place)
      targets.findIdx? (· == sought),
    by
      intro place
      simp only [targets,List.findIdx?_map,Invocation.referent,Worker.address]
      congr 1
      funext arg
      cases eq : arg.pointer <;> simp [Function.comp_apply,cell,places,eq]⟩

private def preparedRoute (refs : References b) [DecidablePred (· ∈ claims)] : Decidable (Route b notes claims i j) := by
  unfold Route
  split
  · unfold Binding
    rw [← refs.agrees]
    infer_instance
  · infer_instance

private def allRoutes (refs : References b) [DecidablePred (· ∈ claims)] : Decidable (∀ pair ∈ b.args.zipIdx, b.Route notes claims pair.1 pair.2) :=
  letI (i j : Nat) : Decidable (b.Route notes claims i j) := preparedRoute refs
  inferInstance

abbrev ProvidesAfter (args : List Nat) (q : Proc) (before after_ : Typing.Frame) (ok : Bool) :=
  ∀ i ∈ List.range after_.size, Typing.Holds after_ i true →
    (i ∉ args → Typing.Holds before i true) ∧
    (∀ pos ∈ args.zipIdx, pos.1 = i → (q.args[pos.2]?).any (q.liveOnExit ok))

abbrev Provided (b : Bridge p texts) (notes : Typing.Notes) (ok : Bool) :=
  ProvidesAfter b.args b.callee.proc.decl (b.mask notes b.pc) (b.mask notes (b.resumes ok)) ok

instance (b : Bridge p texts) : Decidable (b.Provided notes ok) := by unfold Provided; infer_instance

abbrev Exit (b : Bridge p texts) (notes : Typing.Notes) (types : List Ty) (ok : Bool) :=
  returns b.callee ok → b.site.exit ok = C.label (b.resumes ok) ∧ b.resumes ok ∈ b.caller.pcs ∧
    (ok = false → Typing.refuses (Typing.env p b.caller.proc.decl notes.plan) b.pc (info notes b.caller.proc b.pc)
      (.call b.callee.key.1 types b.args [])) ∧ b.Provided notes ok

instance (b : Bridge p texts) [DecidablePred (· ∈ b.caller.pcs)] : Decidable (b.Exit notes types ok) := by unfold Exit; infer_instance

abbrev Valid (b : Bridge p texts) (notes : Typing.Notes) (claims : List Transfers.Formal) (types : List Ty) :=
  b.site.symbol = b.callee.key.2 ∧ b.site.separate b.caller.worker.address ∧
  b.args.length = b.callee.worker.params.length ∧ b.site.args.length = b.args.length ∧
  (∀ pair ∈ b.args.zipIdx, b.Route notes claims pair.1 pair.2) ∧ b.Exit notes types true ∧ b.Exit notes types false

instance validate (b : Bridge p texts) (notes claims types)
    [DecidablePred (· ∈ b.caller.pcs)] [DecidablePred (· ∈ claims)] : Decidable (b.Valid notes claims types) := by
  letI : Decidable (∀ pair ∈ b.args.zipIdx, b.Route notes claims pair.1 pair.2) := allRoutes (references b)
  unfold Valid
  infer_instance

end Bridge
end Vive.Core.Native.ScalarC.Group
