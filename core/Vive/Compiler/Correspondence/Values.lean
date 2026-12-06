-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Control
import Vive.Surface.Body
import Vive.Surface.Annotation

/-! Reconstruct the typed lexical commands before placement or selection.
    The scalar expression theorem separately checks word arithmetic against
    the authored operators. -/
namespace Vive.Compiler.Correspondence.Values
open Core Reference

structure Body where
  frame : Frame.Source
  lines : Array Vive.Source.Line
  observed : Surface.Frame.Observed

def lower (c : Expression.Source) : Result (Surface.ProcedureLayout × Surface.CompiledBody) := do
  let some layout := c.layouts[c.fn.decl.name.text]? | throw "missing value signature"
  let body ← Surface.compileBody c.fn.path c.types c.fn layout c.layouts c.providers none c.operands (observe := true)
  return (layout,body)

/-- Only the checked Surface declaration, lexical names and ABI determine
    the typed body. Generated adapters belong to the same elaboration. -/
def read (c : Expression.Source) (records : List Record) : Result Body := do
  let (layout,compiled) ← lower c
  let scope := if c.types.hosts.isEmpty then none else some <| Thunk.mk fun _ =>
    TypeScope.prepare [] (records.map fun r => (r.name,r.params.length)) c.types.hosts.keys
  let frame : Frame.Source := {
    signature := layout.frame,body := {tokens := #[]},
    expansion := c.expansion,
    resolve := c.resolve,environment := {calls := {aliasScope := scope}}}
  if let some i := c.adapter? then
    let some helper := compiled.helpers[i]? | throw "missing generated worker"
    let some proc := helper.procedure | throw "worker has no signature"
    return ⟨{frame with signature := proc.frame},helper.body,{}⟩
  return ⟨frame,compiled.lines,compiled.observed.getD {}⟩

def Body.commands (b : Body) (input : Checked) (name origin : String) : Result Frame.Script := do
  let (locals,lines) := match b.lines[0]?.map (·.words) with
    | some ("locals" :: locals) => (locals.toArray,b.lines.extract 1 b.lines.size)
    | _ => (#[],b.lines)
  let o := b.observed
  Frame.scriptFrom b.frame input name origin locals lines o.calculations {} o.reads o.predicates o.counts

structure Translation (c : Expression.Source) (ctx : Selection.Context) (graph : Checked) (q : CheckedProc) where
  typed : Surface.Annotation.Certificate c.types c.templates c.fn
  body : Body
  expanded : read c ctx.source.records = .ok body
  contract : Frame.Contract body.frame q
  checked : Frame.Expansion (body.commands ctx.linked q.decl.name q.decl.origin) ctx graph q

def translate (c : Expression.Source) (ctx : Selection.Context) (graph : Checked) (q : CheckedProc) :
    Result (Translation c ctx graph q) := do
  let typing ← (Surface.Annotation.certify c.types c.templates c.fn).mapError fun f =>
    s!"{c.fn.path}:{f.site.line}:{f.site.column}: {f.reason}"
  match h : read c ctx.source.records with
  | .error why => throw why
  | .ok body =>
    let contract ← Frame.contract body.frame q
    let checked ← Frame.certifyCommands ctx graph q (body.commands ctx.linked q.decl.name q.decl.origin)
    return ⟨typing,body,h,contract,checked⟩

structure Certificate (c : Expression.Source) (input graph : Checked) (named : Selection.Names) (q : CheckedProc)
    extends Translation c (Frame.simple input graph named) graph q where
  forward : Alignment.Certificate (Frame.withEntry graph checked.proc) graph q.decl.name
  backward : Alignment.Certificate graph (Frame.withEntry graph checked.proc) q.decl.name

def certify (c : Expression.Source) (input graph : Checked) (named : Selection.Names) (q : CheckedProc) :
    Result (Certificate c input graph named q) := do
  let t ← translate c (Frame.simple input graph named) graph q
  let interpreted := Frame.withEntry graph t.checked.proc
  return ⟨t, ←Alignment.certify interpreted graph q.decl.name, ←Alignment.certify graph interpreted q.decl.name⟩

theorem Certificate.run (cert : Certificate c input graph named q)
    (target : graph.findProc? q.decl.name = some q) :
    (∃ result, Provider.Execution (Frame.withEntry graph cert.checked.proc) policy oracle
      (Machine.frame cert.checked.proc args) [] m before result out after ∧ Link.outcome result = observed) ↔
    (∃ result, Provider.Execution graph policy oracle
      (Machine.frame q args) [] m before result out after ∧ Link.outcome result = observed) :=
  cert.checked.run cert.forward cert.backward target

end Vive.Compiler.Correspondence.Values
