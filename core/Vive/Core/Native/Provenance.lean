-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Export
import Vive.Core.KeyLower
import Vive.Core.Native.WorkerPrototype

namespace Vive.Core.Native

/-- Follow both type and call-context specialization back to the checked
    source. Keep dependencies consumed by specialization or optimization,
    even when the resulting translation unit has no worker for them. -/
def workerProvenance (originals : Std.HashMap String CheckedProc)
    (named : List (ProcInstance × String)) (graph : Checked) (l : Lowering) : List C.Worker := Id.run do
  let names := Std.HashMap.ofList (named.map Prod.swap)
  let row := fun (name : String) (decl : Proc) (symbol signature : Option String) =>
    let inst := names.getD name ⟨name,[]⟩
    let provider := match decl.nativeLeaf with
      | some (.external s) => some s
      | some (.linked w) => some w.symbol
      | _ => none
    (⟨decl.origin,decl.location,inst.name,inst.spelling,symbol,signature,provider⟩ : C.Worker)
  let mut rows := #[]
  let mut seen : Std.HashSet String := {}
  for frame in l.workerFrames do
    let decl := frame.proc.decl
    let name := (frame.callContext.map (·.source)).getD decl.name
    let signature := (l.emitter frame).signature ++ ";"
    rows := rows.push (row name decl (some (l.symbol decl.name)) (some signature))
    seen := seen.insert name
  for q in graph.procs do
    unless seen.contains q.decl.name do
      rows := rows.push (row q.decl.name q.decl none none)
      seen := seen.insert q.decl.name
  for (inst,name) in named do
    unless seen.contains name do
      rows := rows.push (row name originals[inst.name]!.decl none none)
  return rows.toList

end Vive.Core.Native
