-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.DefinitionIndex
import Vive.C.Scalar.Invocation
import Vive.Core.DeferredIndex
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

/-- Preserve first-match lookup, including an unbound place's sentinel. -/
private def addresses (w : Worker) : {read // read = w.address} :=
  let positions := Analysis.Indexed.firstPositions w.vars Variable.place
  let absent := w.vars.length
  ⟨fun place => positions[place]?.getD absent, by
    funext place
    simp only [positions,absent,Analysis.Indexed.firstPositions_eq,Worker.address,List.idxOf,
      List.findIdx_eq_getD_findIdx?,List.findIdx?_map,List.length_map,Function.comp_def]⟩

structure Member (p : Checked) (texts : List String) where
  key : Key
  proc : CheckedProc
  source : p.findProc? key.1 = some proc
  definition : Definition texts key.2
  resolved : Worker.resolve texts key.2 = some definition.worker
  pcs : List Nat
  entry : Entry proc definition.worker pcs
  resultTables : Thunk (ResultTables.Index proc)
  -- All checks for this worker share its frame and the address lookup.
  frame : Workers.Frame proc definition.worker pcs
  addresses : Thunk {read // read = definition.worker.address}

abbrev Member.worker (f : Member p texts) := f.definition.worker

def member (p : Checked) (texts : List String) (key : Key)
    (index : Worker.Index texts := DefinitionIndex.prepare Parser.parseWorker texts) : Result (Member p texts) :=
  match src : p.findProc? key.1, Worker.locateIndexed index key.2 with
  | some q,some ⟨d,dst⟩ =>
    let pcs := Workers.positions q d.worker
    if h : Entry q d.worker pcs then
      .ok ⟨key,q,src,d,dst,pcs,h,Thunk.mk (fun _ => ResultTables.plan q),
        .prepare d.worker.labelIndex pcs ⟨h.2.1,h.2.2.2.2⟩, Thunk.mk (fun _ => addresses d.worker)⟩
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

end Bridge

/-- Workers and host adapters impose different type and ownership requirements
    on the same parsed invocation and its ordered arguments. -/
abbrev Modes (α : Type) := Nat → Nat → Variable → Variable → α → Prop

def Route (w : Worker) (site : Invocation) (params : List Variable) (slots : List α)
    (mode : Modes α) (i j : Nat) : Prop :=
  match Workers.binding w i, params[j]?, slots[j]? with
  | some parent,some child,some slot =>
    mode i j parent child slot ∧ site.args[j]? = some ⟨parent.place,child.pointer⟩ ∧
    site.referent w.address (w.address parent.place) = if child.pointer then some j else none
  | _,_,_ => False

abbrev Enter (caller : Member p texts) (site : Invocation) (args : List Nat) (arity : Nat)
    (params : List Variable) (slots : List α) (mode : Modes α) :=
  site.separate caller.worker.address ∧ args.length = arity ∧ site.args.length = args.length ∧
    (∀ pair ∈ args.zipIdx, Route caller.worker site params slots mode pair.1 pair.2)

private def references (site : Invocation) (addr : Address) : {read // read = site.referent addr} :=
  let cell := fun (arg : Actual) => if arg.pointer then some (addr arg.place) else none
  let targets := Analysis.Indexed.firstPositions site.args cell
  ⟨fun i => targets[some i]?, by
    funext i
    rw [Analysis.Indexed.firstPositions_eq,Invocation.referent]
    congr 1
    funext arg
    cases eq : arg.pointer <;> simp [cell,eq]⟩

instance (caller : Member p texts) (site args arity params slots) (mode : Modes α) [∀ i j p c s, Decidable (mode i j p c s)] :
    Decidable (Enter caller site args arity params slots mode) := by
  let addr := caller.addresses.get
  letI : Decidable (site.separate caller.worker.address) := by
    rw [← addr.property]
    exact decideDistinct _
  -- The reference lookup belongs to this invocation and serves all its arguments.
  let refs := deferredIndex fun _ => references site addr.val
  let children := Analysis.Indexed.ordinals params
  let formals := Analysis.Indexed.ordinals slots
  let actuals := Analysis.Indexed.ordinals site.args
  letI (i j : Nat) : Decidable (Route caller.worker site params slots mode i j) := by
    unfold Route
    rw [← caller.frame.vars.property,children.property,formals.property]
    split
    · rw [← addr.property,← refs.get.property,actuals.property]
      infer_instance
    · infer_instance
  unfold Enter
  infer_instance

namespace Bridge

abbrev mode (b : Bridge p texts) (notes : Typing.Notes) (claims : List Transfers.Formal) : Modes Slot :=
  fun i j parent child slot =>
    parent.ty = child.ty ∧
    ((slot.live || !child.pointer) → Typing.Holds (b.mask notes b.pc) i true) ∧
    (child.pointer = false → (b.callee.key.1,j) ∈ claims)

/-- Unpassed live slots retain their old state. Each occurrence of a
    passed live slot must be present on the callee's selected exit. -/
abbrev ProvidesAfter (args : List Nat) (q : Proc) (before after_ : Typing.Frame) (ok : Bool) :=
  (∀ i ∈ List.range after_.size, Typing.Holds after_ i true → i ∉ args → Typing.Holds before i true) ∧
  (∀ pos ∈ args.zipIdx, Typing.Holds after_ pos.1 true → q.args[pos.2]?.any (q.liveOnExit ok))

instance (args q before after_ ok) : Decidable (ProvidesAfter args q before after_ ok) := by
  let passed := deferredIndex fun _ => Analysis.indexedMembers args.length args
  let live := deferredIndex fun _ => Analysis.indexedMembers args.length (if ok then q.yes else q.no)
  letI := Analysis.decideMembers passed.get
  let slots := Analysis.Indexed.ordinals q.args
  unfold ProvidesAfter Proc.liveOnExit
  rw [← live.get.property]
  simp only [slots.property]
  -- Scan the masks directly. Only newly occupied slots need an argument lookup.
  refine @instDecidableAnd _ _ (@Typing.decideRange _ _ ?_) inferInstance
  intro i
  dsimp only
  rw [Decidable.imp_iff_not_or,Decidable.imp_iff_or_not,Decidable.not_not]
  letI (mask : Typing.Frame) : Decidable (Typing.Holds mask i true) := by
    unfold Typing.Holds
    cases mask[i]? <;> simp [Typing.Found] <;> infer_instance
  infer_instance

abbrev Provided (b : Bridge p texts) (notes : Typing.Notes) (ok : Bool) :=
  ProvidesAfter b.args b.callee.proc.decl (b.mask notes b.pc) (b.mask notes (b.resumes ok)) ok

abbrev Exit (b : Bridge p texts) (notes : Typing.Notes) (types : List Ty) (ok : Bool) :=
  returns b.callee ok → b.site.exit ok = C.label (b.resumes ok) ∧ b.resumes ok ∈ b.caller.pcs ∧
    (ok = false → Typing.refuses (Typing.env p b.caller.proc.decl notes.plan) b.pc (info notes b.caller.proc b.pc)
      (.call b.callee.key.1 types b.args [])) ∧ b.Provided notes ok

abbrev Valid (b : Bridge p texts) (notes : Typing.Notes) (claims : List Transfers.Formal) (types : List Ty) :=
  b.site.symbol = b.callee.key.2 ∧
  Enter b.caller b.site b.args b.callee.worker.params.length b.callee.worker.params b.callee.proc.decl.args (b.mode notes claims) ∧
  b.Exit notes types true ∧ b.Exit notes types false

instance validate (b : Bridge p texts) (notes claims types)
    [DecidablePred (· ∈ b.caller.pcs)] [DecidablePred (· ∈ claims)] : Decidable (b.Valid notes claims types) := by
  letI (i j : Nat) (x y : Variable) (s : Slot) : Decidable (b.mode notes claims i j x y s) := by unfold mode; infer_instance
  unfold Valid Exit Provided
  infer_instance

end Bridge
end Vive.Core.Native.ScalarC.Group
