-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Libraries.Resident
import ViveProofs.Libraries.BTree

/-! An ordered collection or sorting worker occurs once per retained specialization.
    Its signature determines the element type and optional policy. -/
namespace Census

open Vive.Core Vive.Compiler.Correspondence
open Vive.JsonOutput (Value encode object)
open ViveProofs.Libraries.Resident

private def resident (q : CheckedProc) : Value :=
  object [("operation",encode q.decl.sourceName),("worker",encode q.decl.name),
    ("signature",encode (q.decl.args.map fun s => s.ty.spelling))]

private def report (items : List CheckedProc) (field : String) (theorems : List (String × String))
    (assumptions : List String) (check : Unit → Except String α) (moduleName := "Resident") : List (String × Value) :=
  if items.isEmpty then [] else
    let results := match check () with
      | .error why => [("status",encode "unsupported"),("firstUnsupported",encode why)]
      | .ok _ =>
        let proofs := theorems.map fun (role,name) => (role,encode ("ViveProofs.Libraries." ++ moduleName ++ "." ++ name))
        [("status",encode "proved")] ++ proofs ++ [("assumptions",encode assumptions)]
    [(field,object (results ++ [("workers",encode (items.map resident))]))]

private def verdict (rs : List Record) (graph : Checked) (family : Family) (field name : String)
    (comparison := "A supplied comparator terminates, preserves memory and operands, and returns a consistent order code or refuses") :=
  report (graph.procs.filter family.applies) field
    [("theorem",name ++ ".NaturalWorker.correct"),("policyTheorem",name ++ ".byOrder")]
    ["The whole window is in bounds and its indices fit in words",
     "The natural worker takes typed residents with word-sized lengths for owners in the key projection",comparison]
    (fun _ => family.check rs graph)

private def vector (rs : List Record) (graph : Checked) :=
  report (graph.procs.filter KeySort.applies) "vectorKeySort" [("theorem","KeySort.Header.correct")]
    ["The resident vector and each owner in a projected key have word-sized lengths",
     "Each key-value pair has a first field that satisfies the declared structural order"]
    (fun _ => KeySort.check rs graph)

private def cached (rs : List Record) (graph : Checked) :=
  report (graph.procs.filter Cached.applies) "residentCachedSort"
    [("theorem","Cached.Header.correct"),("wordForwarder","Cached.Forward.correct")]
    ["The resident window is valid and its indices fit in words",
     "The projection terminates, preserves the policy and resident, and returns a valid key or refuses",
     "A settlement method terminates, preserves the policy and consumes its key on both exits"]
    (fun _ => Cached.check rs graph)

private def ordered (rs : List Record) (graph : Checked) :=
  report (graph.procs.filter ViveProofs.Libraries.BTree.applies) "orderedQueries"
    [("theorem","Header.correct"),("edge","Edge.Header.correct"),
     ("cursor","Verified.cursor"),("range","Verified.range_")]
    ["The initial tree is balanced with strictly ordered keys and a valid sparse resident store",
     "The query keys have the type and structural order selected by the original map declaration",
     "A cursor or range has the traversal state obtained from opening, stepping or cloning"]
    (fun _ => ViveProofs.Libraries.BTree.check rs graph) "BTree"

private def transfers (rs : List Record) (graph : Checked) :=
  report (graph.procs.filter ViveProofs.Libraries.BTree.Into.applies) "orderedTransfers"
    [("theorem","Into.Verified.found"),("construction","Vacancy.Init.worker"),
     ("history","Into.unread"),("clear","Into.Clear.worker"),("reuse","Into.Reuse.valid"),("disposal","Into.Drop.worker")]
    ["Consuming traversal starts with a balanced tree whose occupied slots are its strictly ordered pairs",
     "The link owner has two words per level in each half, as guaranteed by degree-five occupancy at reserved capacity",
     "An allocated tree reused after exhaustion has space for the initial 20-word node at address 20"]
    (fun _ => ViveProofs.Libraries.BTree.Into.check rs graph) "BTree"

def residentClaims (_valid : Selection.Validation source input graph named root) : List (String × Value) :=
  verdict source.records graph Select.family "residentSelection" "Select" ++
    verdict source.records graph Unstable.family "residentSort" "Unstable" ++
    verdict source.records graph Stable.family "residentStableSort" "Stable"
      "A supplied read-only comparator terminates with an exact three-way code or permitted refusal" ++
    vector source.records graph ++ cached source.records graph ++
    ordered source.records graph ++ transfers source.records graph

end Census
