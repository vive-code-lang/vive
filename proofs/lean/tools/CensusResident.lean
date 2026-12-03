-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Libraries.Resident

/-! A sorting or rank selection worker occurs once per retained specialization.
    Its signature determines the element type and optional policy. -/
namespace Census

open Vive.Core Vive.Compiler.Correspondence
open Vive.JsonOutput (Value encode object)
open ViveProofs.Libraries.Resident

private def resident (q : CheckedProc) : Value :=
  object [("operation",encode q.decl.sourceName),("worker",encode q.decl.name),
    ("signature",encode (q.decl.args.map fun s => s.ty.spelling))]

private def verdict (rs : List Record) (graph : Checked) (family : Family) (field name : String)
    (comparison := "A supplied comparator terminates, preserves memory and operands, and returns a consistent order code or refuses") : List (String × Value) :=
  let items := graph.procs.filter family.applies
  if items.isEmpty then [] else
    let results := match family.check rs graph with
      | .error why => [("status",encode "unsupported"),("firstUnsupported",encode why)]
      | .ok _ =>
        [("status",encode "proved"),("theorem",encode ("ViveProofs.Libraries.Resident." ++ name ++ ".NaturalWorker.correct")),
         ("policyTheorem",encode ("ViveProofs.Libraries.Resident." ++ name ++ ".byOrder")),
         ("assumptions",encode ["The whole window is in bounds and its indices fit in words",
           "The natural worker takes typed residents with word-sized lengths for owners in the key projection",
           comparison])]
    [(field,object (results ++ [("workers",encode (items.map resident))]))]

def residentClaims (_valid : Selection.Validation source input graph named root) : List (String × Value) :=
  verdict source.records graph Select.family "residentSelection" "Select" ++
    verdict source.records graph Unstable.family "residentSort" "Unstable" ++
    verdict source.records graph Stable.family "residentStableSort" "Stable"
      "A supplied read-only comparator terminates with an exact three-way code or permitted refusal"

end Census
