-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Published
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

def certify (src : Frame.Source) (ctx : Selection.Context) (g : Checked) (q : CheckedProc) :
    Result {b : Body src ctx g q // b.Properties} := do
  match read : readProgram src q.decl.origin with
  | .error e => throw e
  | .ok plan =>
    let b ← Frame.certifyCommands ctx g q (plan.script src ctx.linked q.decl.name q.decl.origin)
    let body : Body src ctx g q := by unfold Body; rw [script_eq read]; exact b
    let ranges ← Iteration.checkBody body
    let exits ← verify (Frame.Expansion.source body) q plan.exits.toList
    return ⟨body,Body.traversals (s := src) body ranges.property,plan,read,exits.down⟩

end Body
end Vive.Compiler.Correspondence.Framed
