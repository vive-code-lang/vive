-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Verify
import Vive.Core.Instantiation.Callees
import Vive.Surface.CallPlan

/-! Visit the selected helper graph in postorder. A summary is available
to a caller only after the callee's entire body has been checked. The
returned witness identifies the procedure actually selected by lookup. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference

def promises (g : Checked) (available : Contracts g) (q : CheckedProc) (c : Schema) :
    Verdict (PLift (Promises g q c)) := do
  if width : q.decl.args.length = c.inputs.width+c.output.width then
    let b := Bindings.initial (c.inputs.plan 0) (initial q.decl c.inputs.width).homes
    let proof ← check g q c.output c.result c.inputs.width ⟨0,b⟩ available c.inputs
    return ⟨by
      intro args size enc pol mem fuel final slots done
      have env := enc.entry (size.trans width.symm) (by omega)
      exact proof.down (Known.initial (enc.pass c.parameters) env) done⟩
  throw ⟨none,"argument count differs from the value contract"⟩

def contract (g : Checked) (hints : Hints) (available : Contracts g) (name : String) :
    Verdict (Contract g) := do
  match h : g.findProc? name with
  | none => throw ⟨none,s!"missing worker '{name}'"⟩
  | some q =>
    let schema ← (hints name).mapError (Failure.mk none)
    let proof ← promises g available q schema
    return ⟨name,q,h,schema,proof.down⟩

private def targets (q : CheckedProc) := ((q.callSites.toOption.getD []).map Prod.fst).toArray

def contracts (g : Checked) (root : String) (hints : Hints) : Contracts g := Id.run do
  let some q := g.findProc? root | return {}
  if (targets q).isEmpty then return {}
  let edges := g.procs.foldr (fun q (m : Vive.Surface.CallPlan.Calls) =>
    m.insert q.decl.name (targets q)) {}
  let ordered := (Vive.Surface.CallPlan.analyze edges root).order
  let mut available := {}
  for name in ordered do
    if name != root then
      available := available.insert name (contract g hints available name)
  return available

end Vive.Compiler.ValueABI.Results
