-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.FrameReader
import Vive.Compiler.Correspondence.ReadOrder
import Vive.Compiler.Correspondence.Predicates
import Vive.Compiler.Correspondence.ArithmeticSteps
import Vive.Compiler.Correspondence.Alignment

namespace Vive.Compiler.Correspondence.Frame
open Core Reference

/-- Recursive calls enter the interpreted source definition too. All
    remaining calls use the selected checked bodies or their provider. -/
def withEntry (g : Checked) (q : CheckedProc) : Checked :=
  {g with procs := q :: g.procs.filter (·.decl.name != q.decl.name)}

private theorem here : (withEntry g q).findProc? q.decl.name = some q := by
  simp [withEntry,Checked.findProc?,findDecl?,List.findM?]

structure Expansion (commands : Result Script) (ctx : Selection.Context) (graph : Checked) (q : CheckedProc) where
  script : Script
  parsed : commands = .ok script
  schedule : Schedule script ctx graph
  proc : CheckedProc
  layout : script.interpret ctx graph = .ok proc
  ordered : Order.Valid ⟨script,ctx,graph,schedule⟩ q
  words : ∀ use ∈ script.calculations, use.Valid (Order.Program.read ⟨script,ctx,graph,schedule⟩) q.decl.slots.length
  held : ∀ r ∈ script.reads, r.Valid ⟨script,ctx,graph,schedule⟩ q.decl.slots.length
  predicates : ∀ p ∈ script.predicates, p.Valid ⟨script,ctx,graph,schedule⟩
  name : proc.decl.name = q.decl.name
  local_ : proc.decl.nativeLeaf = none
  concrete : q.decl.nativeLeaf = none

abbrev Expansion.source (t : Expansion commands ctx graph q) : Order.Program :=
  ⟨t.script,ctx,graph,t.schedule⟩

/-- Share the alignment and operand indexes until all written sites are
    checked. Only the expansion is retained in a translation. -/
structure CheckedCommands (commands : Result Script) (ctx : Selection.Context) (graph : Checked) (q : CheckedProc) where
  body : Expansion commands ctx graph q
  positions : Order.Positions body.source q
  lifetimes : Lifetime.Checks body.source q

def certifyCommands (ctx : Selection.Context) (graph : Checked) (q : CheckedProc)
    (commands : Result Script) (bindings : Bindings ctx.linked graph := {}) :
    Result (CheckedCommands commands ctx graph q) := do
  match commands with
  | .error e => throw e
  | .ok script =>
    let schedule ← script.schedule ctx graph
    -- SSA needs the selected callee's frame. Reject a different call before
    -- interpreting a script whose target may lie outside the selected graph.
    let source : Order.Program := ⟨script,ctx,graph,schedule⟩
    let order ← Order.certify source q
    match h : script.interpret ctx graph bindings with
    | .error e => throw e
    | .ok proc =>
      if valid : proc.decl.name = q.decl.name ∧
          proc.decl.nativeLeaf = none ∧ q.decl.nativeLeaf = none then
        let words ← certifyUses source.read q.decl.slots.length script.calculations
        let checks := Lifetime.Checks.prepare source q
        let held ← ReadUse.certify checks
        let tests ← Predicate.certify source
        return ⟨⟨script,rfl,schedule,proc,by rwa [bindings.unique] at h,
          order.valid,words.down,held.down,tests.down,valid.1,valid.2.1,valid.2.2⟩,order,checks⟩
      else throw "expected a concrete framed definition"

structure Translation (s : Source) (ctx : Selection.Context) (graph : Checked) (q : CheckedProc)
    extends Expansion (readScript s ctx.linked q.decl.name q.decl.origin) ctx graph q where
  contract : Contract s q

def translate (s : Source) (ctx : Selection.Context) (graph : Checked) (q : CheckedProc)
    (bindings : Bindings ctx.linked graph := {})
    (observed : {t : Thunk (Result Surface.Frame.ObservedBody) // t.get = readBody s q.decl.origin} :=
      ⟨Thunk.mk fun _ => readBody s q.decl.origin,rfl⟩) : Result (Translation s ctx graph q) := do
  let frame ← contract s q
  let body := (← certifyCommands ctx graph q
    (observedScript s ctx.linked q.decl.name q.decl.origin bindings.scope observed.val.get) bindings).body
  return ⟨by rwa [observed.property,bindings.unique] at body,frame⟩

def simple (input graph : Checked) (named : Selection.Names) : Selection.Context :=
  ⟨Selection.standalone input,input,named,graph.byteData,⟨"",[],default⟩⟩

structure Certificate (s : Source) (input graph : Checked) (named : Selection.Names) (q : CheckedProc)
    extends Translation s (simple input graph named) graph q where
  forward : Alignment.Certificate (withEntry graph proc) graph q.decl.name
  backward : Alignment.Certificate graph (withEntry graph proc) q.decl.name

def certify (s : Source) (input graph : Checked) (named : Selection.Names) (q : CheckedProc) :
    Result (Certificate s input graph named q) := do
  let t ← translate s (simple input graph named) graph q
  let interpreted := withEntry graph t.proc
  return ⟨t, ←Alignment.certify interpreted graph q.decl.name, ←Alignment.certify graph interpreted q.decl.name⟩

/-- The current slot of each operand still in use has a witness at
    its lexical evaluation point in this same history. -/
theorem Expansion.operands (t : Expansion commands ctx graph q)
    (arity : start.size = q.decl.slots.length)
    (ran : Order.Actual graph q policy start pc slots events) :
    ∃ i, Order.Reached t.source q i pc ∧ Order.Authored t.source q.decl policy start i slots events ∧
      ∀ r ∈ t.script.reads, Order.during r i →
        ∃ xs u, xs <+: events ∧ Order.Authored t.source q.decl policy start r.start u xs ∧
          liveAt slots r.saved = liveAt u r.place := by
  obtain ⟨i,reached,history⟩ := t.ordered.prefix arity ran
  refine ⟨i,reached,history,?_⟩
  intro r member during
  have h := t.held r member
  rw [←arity] at h
  exact h.saved member history during

/-- Start anywhere in a real execution. On completion of this operator
    the value and success or failure successor have their source meaning. -/
theorem Expansion.word (cert : Expansion commands ctx graph q)
    (member : u ∈ cert.script.calculations) (size : start.size = q.decl.slots.length)
    (visit : Analysis.Visit (RawStep q policy) start pc slots)
    (at_ : Order.Reached cert.source q u.start pc) (entered : Began cert.script q pc)
    (steps : Steps q policy (u.stop-u.start) pc slots m ok end_ out final) :
    ∃ j body, u.meaning slots.size = .ok body ∧ u.continuation ok = some j ∧
      Order.Reached cert.source q j end_ ∧
      Evaluation graph policy body.result body.actions #[slots] m ok (if ok then u.output out else none) final := by
  have valid := cert.words u member
  rw [←size,←RawStep.size visit] at valid
  obtain ⟨body,authored,span⟩ := valid
  obtain ⟨j,matched,ran⟩ := steps.project cert.ordered member size visit at_ span (Nat.le_refl _) (.inr entered)
  obtain ⟨_,meaning,continuation,eval⟩ := WordUse.Valid.run ⟨body,authored,span⟩ ran
  exact ⟨j,_,meaning,continuation,matched,eval⟩

open Reference.Machine in
/-- Equality of obtainable outcomes, including memory and arbitrary
    external observations. Only the number of pure jumps can differ. -/
theorem Expansion.run (cert : Expansion commands ctx graph q)
    (forward : Alignment.Certificate (withEntry graph cert.proc) graph q.decl.name)
    (backward : Alignment.Certificate graph (withEntry graph cert.proc) q.decl.name)
    (target : graph.findProc? q.decl.name = some q) :
    (∃ result, Provider.Execution (withEntry graph cert.proc) policy oracle
      (frame cert.proc args) [] m before result out after ∧ Link.outcome result = observed) ↔
    (∃ result, Provider.Execution graph policy oracle
      (frame q args) [] m before result out after ∧ Link.outcome result = observed) := by
  have source : (withEntry graph cert.proc).findProc? q.decl.name = some cert.proc := by
    rw [←cert.name]
    exact here
  constructor
  · rintro ⟨result,exec,eq⟩
    obtain ⟨r,run,same⟩ := forward.run source target cert.local_ exec
    exact ⟨r,run,same.symm.trans eq⟩
  · rintro ⟨result,exec,eq⟩
    obtain ⟨r,run,same⟩ := backward.run target source cert.concrete exec
    exact ⟨r,run,same.symm.trans eq⟩

open Reference.Machine in
theorem Certificate.run (cert : Certificate s input graph named q)
    (target : graph.findProc? q.decl.name = some q) :
    (∃ result, Provider.Execution (withEntry graph cert.proc) policy oracle
      (frame cert.proc args) [] m before result out after ∧ Link.outcome result = observed) ↔
    (∃ result, Provider.Execution graph policy oracle
      (frame q args) [] m before result out after ∧ Link.outcome result = observed) :=
  cert.toExpansion.run cert.forward cert.backward target

end Vive.Compiler.Correspondence.Frame
