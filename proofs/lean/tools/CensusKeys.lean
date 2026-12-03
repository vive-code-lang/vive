-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Libraries.StructuralKeys

/-! Structural key workers in an actual specialization. Each request
    names one operation at one concrete type, including its dependencies. -/
namespace Census
open Vive.Core Vive.Compiler.Correspondence
open Vive.JsonOutput (Value encode object)
open ViveProofs.Libraries

def keyClaims (valid : Selection.Validation source input graph named root) : List (String × Value) :=
  let workers := valid.keys.requests.filterMap fun (op,ty) =>
    let name := valid.keys.name op ty
    if (graph.findProc? name).isSome then
      some (object [("operation",encode op.name),("type",encode ty.spelling),("worker",encode name)])
    else none
  if workers.isEmpty then [] else
    let verdict := match StructuralKeys.check valid with
      | .error why => [("status",encode "unsupported"),("firstUnsupported",encode why)]
      | .ok _ =>
        [("status",encode "proved"),("theorem",encode "ViveProofs.Libraries.StructuralKeys.Covered.invoked"),
         ("assumptions",encode ["Inputs have their declared Reference shapes","Selected owner lengths fit in words"])]
    [("structuralKeys",object (verdict ++ [("workers",encode workers)]))]

end Census
