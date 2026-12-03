-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Libraries.Slices

namespace Census

open Vive.Core Vive.Compiler.Correspondence
open Vive.JsonOutput (Value encode object)
open ViveProofs.Libraries

private def sharedWorker (q : CheckedProc) : Value :=
  object [("operation",encode q.decl.sourceName),("worker",encode q.decl.name),
    ("signature",encode (q.decl.args.map fun s => s.ty.spelling))]

def sliceClaims (_valid : Selection.Validation source input graph named root) : List (String × Value) :=
  let items := graph.procs.filter fun q => (Slices.Routine.named q.decl.sourceName).isSome
  if items.isEmpty then [] else
    let results := match Slices.check source.records graph with
      | .error why => [("status",encode "unsupported"),("firstUnsupported",encode why)]
      | .ok _ =>
        [("status",encode "proved"),("theorem",encode "ViveProofs.Libraries.Slices.Verified.sound"),
         ("assumptions",encode ["The shared slices are in bounds and have word-sized lengths",
           "Inspected keys have their declared shapes and word-sized owner contents",
           "Word equality compares word storage",
           "Bound and search partition claims require a sorted input or a monotone test"])]
    [("sharedSlices",object (results ++ [("workers",encode (items.map sharedWorker))]))]

end Census
