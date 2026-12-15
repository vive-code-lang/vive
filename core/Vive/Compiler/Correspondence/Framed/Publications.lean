-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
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

/-- Establish the same lexical origin for a worker's projected member
    at the end of argument preparation, before the joint grant. -/
def WorkerProjection.Valid (x : WorkerProjection) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∃ stop slot, Capture.lookup p.script x.input.ready = .ok stop ∧
    Capture.operand p.script x.input.actual = .ok (.reg slot) ∧
    Nonempty (Grants.Opened x.scope x.term x.input p q stop slot {})

private def WorkerProjection.verify (x : WorkerProjection) (sites : Frame.Order.Positions p q) :
    Result (PLift (x.Valid p q)) := do
  let ⟨stop,ready⟩ ← (Capture.lookup p.script x.input.ready).attach
  let ⟨.reg slot,loc⟩ ← (Capture.operand p.script x.input.actual).attach
    | throw "missing projected worker input"
  let opening ← Grants.opened x.scope x.term x.input sites stop slot {}
  return ⟨stop,slot,ready,loc,⟨opening⟩⟩

def ReturnSite.Verified (site : ReturnSite) (s : Frame.Order.Program) (q : CheckedProc) : Prop :=
  ∀ row, site.tuple? = some row → row.result.Verified s q

def ReturnSite.verify (site : ReturnSite) (checks : Frame.Lifetime.Checks s q) : Result (PLift (site.Verified s q)) := do
  match h : site.tuple? with
  | none => return ⟨by simp [Verified,h]⟩
  | some row =>
    let valid ← row.result.verify checks
    return ⟨by simpa [Verified,h] using valid.down⟩

/-- A top-level result list belongs to its original logical header.
    A lifted function declares its own results before captures are added. -/
def FrameOrigin.outputs (from_ : FrameOrigin) (s : Frame.Source) (ok : Bool) : Option (List String) :=
  match from_ with
  | .authored => some ((exitNames s.body.logical ok).map SourceSlots.operandName)
  | .lifted header .. => header.logical.map fun h =>
    (if ok then h.success else h.failure).map SourceSlots.operandName
  | _ => none

abbrev Program.Declared (p : Program) (s : Frame.Source) :=
  ∀ r ∈ p.exits.toList.filterMap ReturnSite.tuple?,
    p.origin.outputs s r.spec.1 = some (r.result.values.map ReturnedPlace.destination)

abbrev Program.Signatures (p : Program) (s : Frame.Source) :=
  ∀ site ∈ p.exits.toList,
    some (exitNames site.parser.exits true) = p.origin.outputs s true ∧
    some (exitNames site.parser.exits false) = p.origin.outputs s false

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
  obtain ⟨i,active⟩ := h.returned raw (entrySlots_width size) path ret
  exact ⟨pc,events,i,path,ret,active⟩

structure Properties (b : Body src ctx g q) : Prop where
  ranges : b.Traversals
  publications : b.Publications
  calls : ∀ p, readProgram src q.decl.origin = .ok p → ∀ i ∈ p.calls.toList, i.Valid src (Frame.Expansion.source b) q
  loans : ∀ p, readProgram src q.decl.origin = .ok p → LoanOrder.Valid b.script p.calls.toList
  lookup : ∀ p, readProgram src q.decl.origin = .ok p → ∀ x ∈ p.lookups.toList, x.Valid (Frame.Expansion.source b) q
  projected : ∀ p, readProgram src q.decl.origin = .ok p → ∀ x ∈ p.views.toList, x.Valid (Frame.Expansion.source b) q
  workerProjections : ∀ p, readProgram src q.decl.origin = .ok p → ∀ x ∈ p.workerProjections.toList, x.Valid (Frame.Expansion.source b) q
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
  have name : some (exitNames site.parser.exits ok) = some [dst] := by cases ok <;> first | exact yes.trans one | exact no.trans one
  obtain ⟨result,found⟩ := site.singleton (Option.some.inj name) parsed
  exact ⟨result,found,Option.some.inj ((proof.names_at plan mem found).symm.trans one)⟩

def certify (src : Frame.Source) (ctx : Selection.Context) (g : Checked) (q : CheckedProc)
    (bindings : Frame.Bindings ctx.linked g := {})
    (framed : {t : Thunk (Result Program) // t.get = readProgram src q.decl.origin} :=
      ⟨Thunk.mk fun _ => readProgram src q.decl.origin,rfl⟩) : Result {b : Body src ctx g q // b.Properties} := do
  match forced : framed.val.get with
  | .error e => throw e
  | .ok plan =>
    have read := framed.property.symm.trans forced
    let b ← Frame.certifyCommands ctx g q (plan.script src ctx.linked q.decl.name q.decl.origin bindings.scope) bindings
    let ⟨body,positions,checks⟩ : Frame.CheckedCommands (script src ctx.linked q.decl.name q.decl.origin) ctx g q := by
      rw [script_eq read]
      rwa [bindings.unique] at b
    let ranges ← Iteration.checkBody body
    let source := Frame.Expansion.source body
    let sites := Indexed.Sites.ofPositions positions checks
    let exits ← Certification.all (fun x => x.verify checks) plan.exits.toList
    let invocations ← InvocationPlan.all src sites plan.calls.toList
    let loans ← LoanOrder.check body.script plan.calls.toList
    let lookup ← Indexed.Cells.all sites plan.lookups.toList
    let projected ← Indexed.Views.all sites plan.views.toList
    let workerProjections ← Certification.all (fun x => x.verify positions) plan.workerProjections.toList
    let residents ← Indexed.Residents.all sites plan.residentReads.toList
    let enclosing ← Indexed.Parents.all plan sites
    let editor ← Indexed.Edits.Workers.certify g q plan.origin
    let pairs ← PairCall.all src sites plan.pairs.toList
    let callbacks ← EditCall.all src sites plan.editors.toList
    let repeats ← Repeat.all sites plan.repeats.toList
    let stores ← Indexed.all sites plan.stores.toList
    let windows ← Windows.all src checks plan.windows.toList
    let tests ← Condition.all source plan.conditions.toList
    let members ← Collection.all checks plan.members.toList
    if well : plan.Declared src ∧ plan.Signatures src then
      have selected {claim : Program → Prop} (valid : claim plan) (p)
          (eq : readProgram src q.decl.origin = .ok p) : claim p :=
        Except.ok.inj (read.symm.trans eq) ▸ valid
      return ⟨body,{
        ranges := Body.traversals (s := src) body ranges.property
        publications := ⟨plan,read,exits.down⟩
        calls := selected invocations.down
        loans := selected loans.down
        lookup := selected lookup.down
        projected := selected projected.down
        workerProjections := selected workerProjections.down
        residents := selected residents.down
        enclosing := selected enclosing.down
        editor := selected editor.down
        pairs := selected pairs.down
        callbacks := selected callbacks.down
        repeats := selected repeats.down
        stores := selected stores.down
        windows := selected windows.down
        conditions := selected tests.down
        members := selected members.down
        names := selected well.1
        signatures := selected well.2
      }⟩
    else throw "tuple destinations differ from the declared results"

open Frame.Order.Serial (Entry Visit Stack)

variable {f : Machine.Frame} {oracle : Provider.Oracle σ}

/-- A serial prefix reaches one lexical position in a saved activation.
    All observations of that position use the same event history. -/
abbrev AtPrefix (body : Body src ctx g f.proc) (_ : Provider.Prefix g policy oracle root args mem state f ks current host)
    (claim : Frame.Order.Program → Entry σ → Visit σ → Nat → Prop) :=
  ∃ i slots before issued events,
    let entry := Entry.mk f.proc slots before issued
    let visit := Visit.mk f.pc f.slots events current host
    let source := Frame.Expansion.source body
    Stack g policy oracle ⟨root,args,mem,state⟩ entry ks ∧ visit.here source policy oracle entry i ∧
      claim source entry visit i

theorem observe (body : Body src ctx g f.proc) (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host)
    (at_ : ∀ {i slots before issued events},
      let entry := Entry.mk f.proc slots before issued
      let visit := Visit.mk f.pc f.slots events current host
      let source := Frame.Expansion.source body
      Stack g policy oracle ⟨root,args,mem,state⟩ entry ks → visit.here source policy oracle entry i →
        claim source entry visit i) :
    AtPrefix body prefix_ claim := by
  obtain ⟨_,_,_,_,i,saved,now⟩ := body.ordered.joint_prefix (typed _ _ _ _ prefix_).width prefix_
  exact ⟨i,_,_,_,_,saved,now,at_ saved now⟩

end Body
end Vive.Compiler.Correspondence.Framed
