-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.C.Scalar.DefinitionIndex
import Vive.C.Floating.Program
import Vive.Core.Native.FloatingC.Wiring
import Vive.Core.Native.FloatingC.Flow.Image
import Vive.Core.Native.Transfers.Retention

/-!
# Selecting a mixed worker by its actual call symbol

Each group member pairs one selected Core procedure and one parsed
definition. A local instruction has a `Flow.Point`. At a call,
`request?` records the source target and the private C symbol together.
A route identifies each physical argument and its parameter position,
including whether the caller supplies an address or a value. Copies
use retention proved from the reached bodies. Each possible return
continues at the corresponding label of the suspended procedure.
-/

namespace Vive.Core.Native.FloatingC.Group

open C.Floating (Worker Program.resolve)
open C.Scalar (Variable)
open Flow (Request request?)
open Vive.Analysis.Reachable

abbrev Key := String × String

structure Member (p : Checked) (unit : C.TranslationUnit) where
  key : Key
  view : Flow.Image p key.1 key.2 (.ok unit) true
  resolved : C.Floating.Program.resolve unit.definitions key.2 = some view.worker

namespace Member
variable {p : Checked} {u : C.TranslationUnit}

abbrev proc (f : Member p u) := f.view.proc
abbrev worker (f : Member p u) := f.view.worker
abbrev pcs (f : Member p u) := f.view.body.pcs
abbrev request (f : Member p u) := request? f.proc f.worker
def children (f : Member p u) := (f.pcs.filterMap f.request).map Request.key

theorem plain (f : Member p u) : Typing.body f.proc := by
  obtain ⟨q,hit,ordinary⟩ := f.view.typed.entry
  cases Option.some.inj (f.view.selected.symm.trans hit)
  exact ordinary

abbrev Index := C.Scalar.DefinitionIndex C.Floating.Parser.parseWorker

def read (p : Checked) (u : C.TranslationUnit) (index : Index u.definitions) (key : Key)
    (types : Typing.Entries p := Typing.typedEntry p) : Result (Member p u) := do
  let some ⟨d, hit⟩ := C.Scalar.Worker.locateIndexedWith index key.2 | throw s!"missing mixed C definition '{key.2}'"
  match h : Flow.inspectImage p key.1 key.2 u rfl d true types with
  | .ok v => return ⟨key, v, by rw [Flow.worker_at h]; exact hit⟩
  | .error why => throw why

def gather (p : Checked) (u : C.TranslationUnit) (key : Key) (ordinary : Key → Bool := fun _ => true)
    (index : Index u.definitions := .prepare _ u.definitions) : Result (List (Member p u)) :=
  let types := Typing.Family.prepare p key.1
  Analysis.Reachable.collectFromRoots [key] (fun k => read p u index k types.select)
    (fun m => m.map (fun f => (children f).filter ordinary)) (·.toOption.toList)

def seeds (members : List (Member p u)) : List Transfers.Formal :=
  let calls := members.flatMap fun f => f.pcs.filterMap f.request
  let values := Analysis.withMembers members.length (calls.map Request.key) fun called =>
    members.flatMap fun f =>
      if called f.key then f.worker.params.zipIdx.filterMap fun (v,j) => if v.pointer then none else some (f.key.1,j)
      else []
  let copies := Analysis.withMembers calls.length (members.map Member.key) fun ordinary =>
    calls.flatMap fun r => if ordinary r.key then r.site.copies.map (fun (j,_) => (r.name,j)) else []
  values ++ copies

def returns (f : Member p u) (ok : Bool) :=
  f.pcs.any fun k => match f.proc.code[k]? with
    | some (.ret flag) => flag == ok
    | _ => false

theorem returns_at {f : Member p u} (at_ : pc ∈ f.pcs) (h : f.proc.code[pc]? = some (.ret ok)) : f.returns ok :=
  List.any_eq_true.mpr ⟨pc, at_, by simp [h]⟩

end Member

structure Bridge (p : Checked) (u : C.TranslationUnit) where
  caller : Member p u
  pc : Nat
  call : Request
  callee : Member p u

namespace Bridge
variable (b : Bridge p u)

def resume (ok : Bool) := if ok then b.call.yes else b.call.no

abbrev Source := b.caller.request b.pc = some b.call

abbrev wiring : Wiring.Layout :=
  ⟨b.caller.view.places,b.caller.worker.address,b.call.args,b.call.site,b.callee.worker.params,b.callee.proc.decl⟩

abbrev kept (claims : List Transfers.Formal) (j : Nat) := (b.callee.key.1,j) ∈ claims

abbrev Binding (claims : List Transfers.Formal) := b.wiring.Binding (b.kept claims)
abbrev Route (claims : List Transfers.Formal) := b.wiring.Route (b.kept claims)

abbrev Exit (ok : Bool) :=
  b.callee.returns ok → b.call.site.exit ok = C.label (b.resume ok) ∧ b.resume ok ∈ b.caller.pcs

abbrev Valid (claims : List Transfers.Formal) :=
  b.callee.key = b.call.key ∧ b.call.site.separate b.caller.worker.address ∧
  b.call.args.length = b.callee.worker.params.length ∧ b.call.site.args.length = b.call.args.length ∧
  (∀ pair ∈ b.call.args.zipIdx, b.Route claims pair.1 pair.2) ∧ b.Exit true ∧ b.Exit false

theorem Valid.connected {b : Bridge p u} (h : b.Valid claims) : b.wiring.Connected (b.kept claims) :=
  ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem Valid.after {b : Bridge p u} (valid : b.Valid claims) (ok : Bool) : b.Exit ok := by
  obtain ⟨_, _, _, _, _, yes, no⟩ := valid
  cases ok <;> assumption

theorem Valid.selected {b : Bridge p u} (valid : b.Valid claims) : p.findProc? b.call.name = some b.callee.proc := by
  rw [← show b.callee.key.1 = b.call.name from congrArg Prod.fst valid.1]
  exact b.callee.view.selected

theorem Valid.resolved {b : Bridge p u} (valid : b.Valid claims) :
    C.Floating.Program.resolve u.definitions b.call.site.symbol = some b.callee.worker := by
  rw [← show b.callee.key.2 = b.call.site.symbol from congrArg Prod.snd valid.1]
  exact b.callee.resolved

end Bridge

end Vive.Core.Native.FloatingC.Group
