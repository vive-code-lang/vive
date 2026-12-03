-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Source
import Vive.Compiler.Correspondence.Marked.Buffer
import Vive.Compiler.Correspondence.Whole

/-! Validate the source prescription against the exact selected worker.
The input and output role contract, dispatch names and call arguments
are checked independently of the generated command lines. -/
namespace Vive.Compiler.Correspondence.Operation
open Core Reference

structure Certificate (source : Client) (graph : Checked) (worker : CheckedProc) where
  identified : worker.decl.sourceName = source.authored.name.text
  presented : Represents worker source.frame false
  plan : Script source graph
  parsed : read source graph = .ok plan
  verified : Marked.Validation worker plan.protocol

def certify (source : Client) (graph : Checked) (worker : CheckedProc) :
    Result (Certificate source graph worker) :=
  if id : worker.decl.sourceName = source.authored.name.text then
    if fits : Represents worker source.frame false then
      match parsed : read source graph with
      | .error why => .error why
      | .ok plan => do
        let result ← Marked.validate worker plan.protocol
        return ⟨id,fits,plan,parsed,result.down⟩
    else .error "incorrect public roles, anchor or exit occupancy"
  else .error "different private operation name"

variable {policy : RunPolicy}

theorem Certificate.follows (cert : Certificate c graph q) (arity : args.size = q.decl.args.length)
    (seen : Marked.Observes graph policy oracle q 0 (entrySlots q args) m h calls point n k) :
    Follows ⟨entrySlots q args,calls⟩ cert.plan calls point :=
  Script.follows (cert.verified.allows arity seen)

theorem Certificate.execution (cert : Certificate c graph q) (arity : args.size = q.decl.args.length)
    (seen : Provider.Execution graph policy oracle (Machine.frame q args) [] m h (.returned ok out) n k) :
    ∃ calls, Marked.History graph policy oracle q 0 (entrySlots q args) m h calls ok out n k ∧
      Follows ⟨entrySlots q args,calls⟩ cert.plan calls (.returned ok out) ∧ ∀ r ∈ calls, r.indexed := by
  obtain ⟨calls,body⟩ := Marked.History.ofExecution seen
  exact ⟨calls,body,cert.follows arity body,Marked.Observes.exchanges body⟩

structure Stored (catalog : Catalog) (names : Selection.Names) (graph : Checked) (q : CheckedProc) where
  source : Frame.Source
  archived : Whole.read catalog names q.decl.name = .ok (some (.framed source))
  origin : Surface.Operations.Unit
  original : source.operation? = some origin
  meaning : Certificate (client origin source.resolve names) graph q

def stored (catalog : Catalog) (names : Selection.Names) (graph : Checked) (q : CheckedProc) :
    Result (Option (Stored catalog names graph q)) :=
  match archived : Whole.read catalog names q.decl.name with
  | .error why => .error why
  | .ok (some (.framed source)) =>
    match original : source.operation? with
    | none => .ok none
    | some raw => do
      let proof ← certify (client raw source.resolve names) graph q
      return some ⟨source,archived,raw,original,proof⟩
  | .ok _ => .ok none

end Vive.Compiler.Correspondence.Operation
