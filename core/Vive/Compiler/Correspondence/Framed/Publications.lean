-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Published
import Vive.Compiler.Correspondence.Framed.Repeat.Check
import Vive.Compiler.Correspondence.Framed.EditCall.Check
import Vive.Compiler.Correspondence.Framed.PairCall.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Origin
import Vive.Compiler.Correspondence.Framed.LoanOrder
import Vive.Compiler.Correspondence.Framed.Windows.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Code
import Vive.Compiler.Correspondence.Framed.Choices
import Vive.Compiler.Correspondence.Framed.Membership.Checks
import Vive.Compiler.Correspondence.Framed.Traversals

/-! Link the ordered written exits of a lexical scope to their verified
    result lifetimes and to the observations of its concrete worker. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame.Order (Actual Reached Projected)

def ReturnSite.Verified (site : ReturnSite) (s : Frame.Order.Program) (q : CheckedProc) : Prop :=
  ∀ row, site.tuple? = some row → row.result.Verified s q

def ReturnSite.verify (site : ReturnSite) (s : Frame.Order.Program) (q : CheckedProc) :
    Result (PLift (site.Verified s q)) := do
  match h : site.tuple? with
  | none => return ⟨by simp [Verified,h]⟩
  | some row =>
    let valid ← row.result.verify s q
    return ⟨by simpa [Verified,h] using valid.down⟩

private def verify (s : Frame.Order.Program) (q : CheckedProc) :
    (xs : List ReturnSite) → Result (PLift (∀ x ∈ xs, x.Verified s q))
  | [] => .ok ⟨by simp⟩
  | x :: xs => do
    let site ← x.verify s q
    let rest ← verify s q xs
    return ⟨List.forall_mem_cons.mpr ⟨site.down,rest.down⟩⟩

/-- A top-level result list belongs to its original logical header.
    A lifted function declares its own results before captures are added. -/
def FrameOrigin.outputs (from_ : FrameOrigin) (s : Frame.Source) (ok : Bool) : Option (List String) :=
  match from_ with
  | .authored => s.body.logical.map (exitNames · ok)
  | .lifted header .. => header.logical.map (fun h => if ok then h.success else h.failure)
  | _ => none

abbrev Program.Declared (p : Program) (s : Frame.Source) :=
  ∀ r ∈ p.exits.toList.filterMap ReturnSite.tuple?,
    p.origin.outputs s r.spec.1 = some (r.result.values.map ReturnedPlace.destination)

abbrev Program.Signatures (p : Program) (s : Frame.Source) :=
  ∀ site ∈ p.exits.toList,
    site.declared?.map (exitNames · true) = p.origin.outputs s true ∧
    site.declared?.map (exitNames · false) = p.origin.outputs s false

namespace Body
variable {src : Frame.Source} {ctx : Selection.Context} {g : Checked} {q : CheckedProc}

def Publications (b : Body src ctx g q) : Prop :=
  ∃ p, readProgram src q.decl.origin = .ok p ∧ ∀ site ∈ p.exits.toList, site.Verified (Frame.Expansion.source b) q

/-- The exit sites cover exactly the written exits of the active scope
    in source order. Every parsed tuple in that sequence has a checked
    result plan for the lexical command history. -/
theorem Publications.scope {b : Body src ctx g q} (h : b.Publications) :
    ∃ outer p scope, readProgram src q.decl.origin = .ok p ∧ readFlow src = .ok outer ∧ meaning src q.decl.origin outer = .ok p ∧
      p.script src ctx.linked q.decl.name q.decl.origin = .ok b.script ∧ scopeAt outer p.scopePath = some scope ∧
      p.origin.exits scope = p.exits.map ReturnSite.header ∧
      ∀ site ∈ p.exits.toList, site.Verified (Frame.Expansion.source b) q := by
  obtain ⟨p,raw,ready⟩ := h
  obtain ⟨outer,read,plan,complete⟩ := readProgram_lexical raw
  obtain ⟨scope,selected,_,exits⟩ := complete.atScope
  exact ⟨outer,p,scope,raw,read,plan,(script_eq raw).symm.trans b.parsed,selected,exits,ready⟩

/-- At an actual return, the selected exit agrees with the written tuple.
    Each destination has its operand's value from the prefix ending at
    that operand's evaluation, before publication and subsequent effects. -/
theorem Publications.returned {initial : Slots} {b : Body src ctx g q} (h : b.Publications)
    (raw : readProgram src q.decl.origin = .ok p)
    (size : initial.size = q.decl.slots.length)
    (actual : Actual g q policy initial pc out events) (ret : q.code[pc]? = some (.ret ok)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧ Projected (Frame.Expansion.source b) q policy initial i out events ∧
      ∀ site ∈ p.exits.toList, ∀ row, site.tuple? = some row → row.result.returnPC b.script = .ok i →
        row.spec.1 = ok ∧ row.result.Timeline (Frame.Expansion.source b) q policy initial out events := by
  obtain ⟨_,made,ready⟩ := h
  cases Except.ok.inj (made.symm.trans raw)
  obtain ⟨i,at_,visit⟩ := b.ordered.project size actual
  refine ⟨i,at_,visit,?_⟩
  intro site member row parsed selected
  have holds := ready site member row parsed
  refine ⟨?_, holds.timeline size selected visit⟩
  obtain ⟨last,hit,exit_,_⟩ := holds
  cases Except.ok.inj (hit.symm.trans selected)
  have want := b.schedule.halt exit_
  have got := b.ordered.exit at_ ret
  exact Frame.Statement.halt.inj (Option.some.inj (want.symm.trans got))

/-- Recover the tuple observations from a completed execution under
    any provider. The selected typed return may also be implicit. -/
theorem Publications.execution {b : Body src ctx g q} (h : b.Publications)
    (raw : readProgram src q.decl.origin = .ok p) (size : args.size = q.decl.args.length)
    (run : Provider.Execution g policy oracle (Machine.frame q args) [] m state (.returned ok slots) mem final) :
    ∃ pc events i, Actual g q policy (entrySlots q args) pc slots events ∧ q.code[pc]? = some (.ret ok) ∧
      Reached (Frame.Expansion.source b) q i pc ∧ Projected (Frame.Expansion.source b) q policy (entrySlots q args) i slots events ∧
      ∀ site ∈ p.exits.toList, ∀ row, site.tuple? = some row → row.result.returnPC b.script = .ok i →
        row.spec.1 = ok ∧ row.result.Timeline (Frame.Expansion.source b) q policy (entrySlots q args) slots events := by
  obtain ⟨pc,events,path,ret⟩ := Frame.Order.execution run
  obtain ⟨i,active⟩ := h.returned raw (by simp [entrySlots,Proc.slots,size]) path ret
  exact ⟨pc,events,i,path,ret,active⟩

structure Properties (b : Body src ctx g q) : Prop where
  ranges : b.Traversals
  publications : b.Publications
  calls : ∀ p, readProgram src q.decl.origin = .ok p → ∀ i ∈ p.calls.toList, i.Valid src (Frame.Expansion.source b) q
  loans : ∀ p, readProgram src q.decl.origin = .ok p → LoanOrder.Valid b.script p.calls.toList
  lookup : ∀ p, readProgram src q.decl.origin = .ok p → ∀ x ∈ p.lookups.toList, x.Valid (Frame.Expansion.source b) q
  projected : ∀ p, readProgram src q.decl.origin = .ok p → ∀ x ∈ p.views.toList, x.Valid (Frame.Expansion.source b) q
  residents : ∀ p, readProgram src q.decl.origin = .ok p → ∀ x ∈ p.residentReads.toList, x.Valid (Frame.Expansion.source b) q
  enclosing : ∀ p, readProgram src q.decl.origin = .ok p → Indexed.Parents.CheckedInputs p (Frame.Expansion.source b) q
  editor : ∀ p, readProgram src q.decl.origin = .ok p → Indexed.Edits.Workers.Recognized g q p.origin
  pairs : ∀ p, readProgram src q.decl.origin = .ok p → ∀ w ∈ p.pairs.toList, PairCall.Valid src (Frame.Expansion.source b) q w
  callbacks : ∀ p, readProgram src q.decl.origin = .ok p → ∀ w ∈ p.editors.toList, EditCall.Valid src (Frame.Expansion.source b) q w
  repeats : ∀ p, readProgram src q.decl.origin = .ok p → ∀ w ∈ p.repeats.toList, Repeat.Valid w (Frame.Expansion.source b) q
  stores : ∀ p, readProgram src q.decl.origin = .ok p → ∀ w ∈ p.stores.toList, w.Valid (Frame.Expansion.source b) q
  windows : ∀ p, readProgram src q.decl.origin = .ok p → ∀ i ∈ p.windows.toList, i.Valid src (Frame.Expansion.source b) q
  conditions : ∀ p, readProgram src q.decl.origin = .ok p → ∀ i ∈ p.conditions.toList, i.Checked (Frame.Expansion.source b)
  members : ∀ p, readProgram src q.decl.origin = .ok p → ∀ i ∈ p.members.toList, i.Correct (Frame.Expansion.source b) q
  names : ∀ p, readProgram src q.decl.origin = .ok p → p.Declared src
  signatures : ∀ p, readProgram src q.decl.origin = .ok p → p.Signatures src

theorem Properties.separated {b : Body src ctx g q} {k : Nat} {fields : List String} (proof : b.Properties)
    (plan : readProgram src q.decl.origin = .ok p) (member : site ∈ p.calls.toList)
    (call : site.call b.script = .ok inv) (arg : site.arguments.expanded[k]? = some e)
    (loan : site.arguments.scope.loan? e = some (base,fields)) :
    InvocationPlan.Separated (Frame.Expansion.source b) p.calls.toList site inv k base fields :=
  LoanOrder.Valid.separates (proof.loans p plan) (proof.calls p plan) member call arg loan

theorem Properties.names_at {b : Body src ctx g q} (proof : b.Properties) (plan : readProgram src q.decl.origin = .ok p)
    (exit_ : site ∈ p.exits.toList) (tuple : site.tuple? = some row) :
    p.origin.outputs src row.spec.1 = some (row.result.values.map ReturnedPlace.destination) :=
  proof.names p plan _ (List.mem_filterMap.mpr ⟨site,exit_,tuple⟩)

theorem Properties.singleton {b : Body src ctx g q} (proof : b.Properties) (plan : readProgram src q.decl.origin = .ok p)
    (mem : site ∈ p.exits.toList) (one : p.origin.outputs src ok = some [dst])
    (parsed : Statement.parse site.parser site.header = .ok (.returnValues ok [e])) :
    ∃ result : Returned ok [e], site.tuple? = some ⟨(ok,[e]),result⟩ ∧
      result.values.map ReturnedPlace.destination = [dst] := by
  obtain ⟨yes,no⟩ := proof.signatures _ plan _ mem
  have name : site.declared?.map (exitNames · ok) = some [dst] := by cases ok <;> first | exact yes.trans one | exact no.trans one
  obtain ⟨result,found⟩ := site.singleton name parsed
  exact ⟨result,found,Option.some.inj ((proof.names_at plan mem found).symm.trans one)⟩

def certify (src : Frame.Source) (ctx : Selection.Context) (g : Checked) (q : CheckedProc)
    (bindings : Frame.Bindings ctx.linked g := {}) : Result {b : Body src ctx g q // b.Properties} := do
  match read : readProgram src q.decl.origin with
  | .error e => throw e
  | .ok plan =>
    let b ← Frame.certifyCommands ctx g q (plan.script src ctx.linked q.decl.name q.decl.origin bindings.scope) bindings
    let body : Body src ctx g q := by unfold Body; rw [script_eq read]; rwa [bindings.unique] at b
    let ranges ← Iteration.checkBody body
    let exits ← verify (Frame.Expansion.source body) q plan.exits.toList
    let invocations ← InvocationPlan.all src (Frame.Expansion.source body) q plan.calls.toList
    let loans ← LoanOrder.check body.script plan.calls.toList
    let sites := Thunk.mk fun _ => Indexed.sites (Frame.Expansion.source body) q
    let lookup ← Indexed.Cells.all (Frame.Expansion.source body) q sites plan.lookups.toList
    let projected ← Indexed.Views.all (Frame.Expansion.source body) q sites plan.views.toList
    let residents ← Indexed.Residents.all (Frame.Expansion.source body) q sites plan.residentReads.toList
    let enclosing ← Indexed.Parents.all plan (Frame.Expansion.source body) q sites
    let editor ← Indexed.Edits.Workers.certify g q plan.origin
    let pairs ← PairCall.all src (Frame.Expansion.source body) q sites plan.pairs.toList
    let callbacks ← EditCall.all src (Frame.Expansion.source body) q sites plan.editors.toList
    let repeats ← Repeat.all (Frame.Expansion.source body) q sites plan.repeats.toList
    let stores ← Indexed.all (Frame.Expansion.source body) q plan.stores.toList sites
    let windows ← Windows.all src (Frame.Expansion.source body) q plan.windows.toList
    let tests ← Condition.all (Frame.Expansion.source body) plan.conditions.toList
    let members ← Collection.all (Frame.Expansion.source body) q plan.members.toList
    if well : plan.Declared src ∧ plan.Signatures src then
      return ⟨body,Body.traversals (s := src) body ranges.property,⟨plan,read,exits.down⟩,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact invocations.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact loans.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact lookup.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact projected.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact residents.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact enclosing.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact editor.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact pairs.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact callbacks.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact repeats.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact stores.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact windows.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact tests.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact members.down,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact well.1,by
        intro p eq
        cases Except.ok.inj (read.symm.trans eq)
        exact well.2⟩
    else throw "tuple destinations differ from the declared results"

end Body
end Vive.Compiler.Correspondence.Framed
