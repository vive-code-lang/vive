-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Suppliers
import ViveProofs.Expressions.Resources.Agreement
import Vive.Compiler.Correspondence.Link.Typed

/-! Check the linked procedure against the independently reconstructed
    values in its own lexical namespace. External callees retain their
    supplier interpretation, including their public formal roles. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference Lexical.Owned
open FrameOccupancy.Composition (Inputs)

structure Declared (src : Meaning) (name : String) where
  body : Expression.Source
  selected : src.program.source name = some body
  layout : Exact.Signature
  resolved : Exact.signature body = .ok layout

theorem Declared.projection (d : Declared src name) :
    ∃ f n, Marked.Body.interface d.body = .ok f ∧ Marked.Body.arity d.body.types d.body.fn.result = .ok n ∧
      (src.program.contracts name).projection = ⟨f.ports.tag,f.ports.tag+n,Exact.loanSlots d.body f⟩ := by
  have layout : src.program.contracts name = d.layout := Exact.authored d.selected d.resolved
  rw [layout]
  exact Exact.result_layout d.resolved

private def declaration (s : Meaning) (name : String) : Result (Declared s name) :=
  match h : s.program.source name with
  | none => .error s!"missing source declaration '{name}'"
  | some body =>
    match l : Exact.signature body with
    | .error why => .error why
    | .ok layout => .ok ⟨body,h,layout,l⟩

structure Verified (s : Meaning) (g : Checked) (name target : String) where
  worker : CheckedProc
  selected : g.findProc? target = some worker
  labels : Labels
  records : labels.workers.records = g.records
  found : labels.target name = target
  lexical : CheckedProc
  entry : labels.workers.findProc? name = some lexical
  link : Link.Certificate labels.workers g labels.target name false
  linked : Link.certify labels.workers g labels.target name false = .ok link
  coupled : Coupled s.suppliers labels.workers
  original : Declared s name
  family : Exact.Family s.program labels.workers
  notes : Typing.Notes
  typed : Typing.WellTyped labels.workers name notes
  available : Available labels.workers

private def verifyAt (s : Meaning) (g : Checked) (labels : Labels) (records : labels.workers.records = g.records)
    (name target : String) : Result (Verified s g name target) := do
  if h : labels.target name = target then
    let o ← declaration s name
    match a : labels.workers.findProc? name, b : g.findProc? target with
    | some source, some worker =>
      match l : Link.certify labels.workers g labels.target name false with
      | .error why => throw why
      | .ok link =>
        let family ← Exact.verify s.program labels.workers
        if ready : Available labels.workers then
          let typed ← (Typing.certify labels.workers name).mapError (·.reason)
          let same ← align s.suppliers labels.workers name
          return ⟨worker,b,labels,records,h,source,a,link,l,same.down,o,family.down,typed.val,typed.property,ready⟩
        else throw "unavailable provider context"
    | _,_ => throw s!"missing worker for '{name}'"
  else throw s!"'{name}' selects '{labels.target name}'"

def verify (m : Meaning) (g : Checked) (names : Selection.Names) (name target : String) :=
  verifyAt m g (m.declarations.labels g names) rfl name target

namespace Verified
variable (c : Verified src g name target)

theorem deployed : g.findProc? (c.labels.target name) = some c.worker := by
  rw [c.found]; exact c.selected

theorem providers : Agrees src.suppliers c.labels.workers := c.coupled.agrees

include c in
theorem included : (src.program.source name).isSome := by rw [c.original.selected]; rfl

def session (policy : RunPolicy) {oracle : Provider.Oracle σ}
    (inputs : Inputs g.records c.worker.decl args) (supplies : Provider.Supplies g oracle (Typed.Reply g.records))
    (m : Memory) (h : σ) : Exact.Session c.labels.workers σ := by
  have typed : Inputs c.labels.workers.records c.lexical.decl args := by
    rw [c.records]
    exact (c.link.frame c.entry c.deployed).inputs inputs
  exact ⟨policy,oracle,name,c.notes,c.lexical,c.entry,c.available,c.typed,
    args,typed,Link.supplies c.linked c.records supplies,m,h⟩

theorem emits_iff (inputs : Inputs g.records c.worker.decl args) (supplies : Provider.Supplies g oracle (Typed.Reply g.records)) :
    src.produces policy oracle name args m h ok values out z ↔
      Exact.Emits src.program name g policy oracle c.worker args m h ok values out z := by
  let ctx := c.session policy inputs supplies m h
  calc
    _ ↔ Exact.Emits src.program name c.labels.workers policy oracle c.lexical args m h ok values out z := by
      unfold Meaning.produces Meaning.supply
      rw [c.providers _ policy oracle]
      exact c.family.emits_iff ctx c.included
    _ ↔ _ := by
      exact exists_congr (fun _ => and_congr (c.link.returned c.entry c.deployed) Iff.rfl)

end Verified

end ViveProofs.Expressions.Resources
