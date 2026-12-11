-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement.Render
import Vive.Core.CLayout.Types
import Vive.Core.Native.Assembly
import Vive.Core.Native.BoundWorker
import Vive.Core.Native.ForeignWorker
import Vive.Core.Native.Scalar

/-! C adapters for procedures implemented outside the checked instruction body. -/
namespace Vive.Core.Native

private def forward (prototype declaration target : String) (args : List String) : String :=
  declaration ++ C.function prototype [.text ("  return " ++ target ++ "(" ++ String.intercalate ", " args ++ ");")]

private def Emitter.linkedBody (e : Emitter) (prototype : String) (worker : LinkedWorker) (direct : Bool) : String :=
  if direct then
    if e.bound.forwarding?.isSome then BoundWorker.invoke e worker prototype e.bound.fixed
    else
      let link := directWorker worker e.layout e.proc.decl.args e.valueInputs true
      forward prototype ("extern " ++ link.prototype ++ ";\n") link.symbol link.operands
  else
    let args := (List.range e.argumentCount).map fun i =>
      (if e.supplied.val.contains i then "(void *)&a" else "(void *)a") ++ toString i
    let banks := if worker.banks then "banks" else "NULL"
    let (decl,target) := match e.layout.imports? with
      | some impl => ("", impl.symbol ++ ".call_" ++ worker.symbol)
      | none => (s!"struct vive_row;\nextern int {worker.symbol}({workerParams e.argumentCount});\n",worker.symbol)
    forward prototype decl target (banks :: args)

def Emitter.leafBody (e : Emitter) (prototype : String) (direct : String → Bool) : NativeLeaf → Result String
  | .linked w => pure (e.linkedBody prototype (workerLink w.toLinkedWorker e.fpEnvironment) (direct e.proc.decl.name))
  | .ambient op =>
    ambientBody e.admittedFP op (e.toModule.symbol e.proc.decl.name) prototype
      (fun i => if e.supplied.val.contains i then s!"a{i}" else s!"(*a{i})")
  | .assembly variants => pure (e.assemblyBody prototype variants)
  | .region address extent => e.regionBody prototype address extent
  | .external symbol | .indirect symbol => pure (e.foreignBody prototype symbol e.graph.records)

end Vive.Core.Native
