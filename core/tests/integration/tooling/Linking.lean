-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.Parser
import Vive.Compiler.Load
import Vive.Compiler.Correspondence.Move
import Vive.Compiler.Package.Admission
open Vive Core Compiler.Correspondence

private def library := "
pub record Pair first:word second:word
pub proc digest<T> in key:ref<T> h?:word ok = h err =
  ref.hash h key
  return ok
end
pub proc emit in bytes:bytes h:word ok = err =
  eq h 0 -> yes no
yes:
  return ok
no:
  return err
end
"

private def client := "
pub proc entry in p:ref<Pair> h?:word ok = h err =
  call digest p h ?
  call emit \"ok\" h else refused
  return ok
refused:
  clear h
  return err
end
"

private def test : Result Unit := do
  let lib ← Compiler.Package.admit {package := "lib@1"} [← Source.parse library (some "lib@1/main.vive")] [] {}
  let build := fun (body : String) => do
    Compiler.Package.admit {package := "app@1"} [← Source.parse body (some "app@1/app.vive")] [lib.image] {}
  let app ← build client
  let deps := {lib.image with members := lib.image.members.map fun m =>
    if m.signature.name == "emit" then {m with body := none} else m}
  let units := [deps,app.image]
  let p ← Compiler.Package.link units
  let (g,names) ← p.prepareRoots "entry"
  let validate := fun q => Selection.validate (Selection.packages units) p q names "entry"
  let cert ← validate g
  let moved ← build (client.replace "entry" "main")
  let after ← Compiler.Package.link [moved.image,deps]
  discard <| Move.certify p after (fun n => if n == "entry" then "main" else n) "entry"
  if (validate {g with byteData := #[]}).isOk then throw "accepted a dislocated literal"
  let change := fun (n : String) (f : CheckedProc → CheckedProc) =>
    {g with procs := g.procs.map fun q => if q.decl.name == n then f q else q}
  let fieldFold := cert.keys.name .foldRef (.named "Pair" [])
  let swapped := change fieldFold fun q =>
    let code := q.code.map fun
      | .step (.borrow d s ⟨true,[n]⟩) y z => .step (.borrow d s ⟨true,[1-n]⟩) y z
      | i => i
    Selection.physical q.decl code q.cleanup q.occupancy
  if (validate swapped).isOk then throw "accepted a swapped pair of equally typed key fields"
  -- Even if a generator defect supplied the same bad worker twice,
  -- the field traversal comes from the original nominal declaration.
  let corrupt := {cert.keys with library := swapped}
  if (Traversal.check p.records swapped corrupt corrupt.requests).isOk then
    throw "accepted a generator which reverses record fields"
  let some name := Selection.symbolOf names ⟨"emit",[]⟩ | throw "missing opaque worker"
  let changed := change name fun q =>
    match q.decl.nativeLeaf with
    | some (.linked leaf) => {q with decl := {q.decl with nativeLeaf := some (.linked {leaf with withoutRefusal := true})}}
    | _ => q
  if (validate changed).isOk then throw "accepted a provider with a different refusal contract"

private def compareKeys : Result Unit := do
  let p ← Compiler.fromSource "record Item payload:word order first:word order second:word
proc compare in a:ref<Item> b:ref<Item> order?:word ok = order err =
  ref.cmp order a b
  return ok
end"
  let (g,named) ← p.prepareRoots "compare"
  let cert ← Selection.validate (Selection.standalone p) p g named "compare"
  let target := cert.keys.name .compareRef (.named "Item" [])
  let procs := g.procs.map fun q =>
    if q.decl.name != target then q else
    let code := q.code.map fun
      | .step (.cmp .eq lhs rhs) y z => .step (.cmp .eq lhs rhs) z y
      | other => other
    Selection.physical q.decl code q.cleanup q.occupancy
  let changed := {g with procs}
  if (Traversal.check p.records changed cert.keys cert.keys.requests).isOk then
    throw "compared another field after an unequal ordered field"

private def callback : IO Unit := do
  let p ← IO.ofExcept (Compiler.fromFiles (← Source.load "tests/integration/foreign_callback/lines.vive"))
  let (g,names) ← IO.ofExcept (p.prepareRoots "score")
  let validate := fun q => Selection.validate (Selection.standalone p) p q names "score"
  discard <| IO.ofExcept (validate g)
  let procs := g.procs.map fun q => {q with decl := {q.decl with callback := none}}
  if (validate {g with procs}).isOk then throw (IO.userError "accepted a lost callback")

private def frameMasks : Result Unit := do
  let high := 2^191 + 1
  let sites : Array Nat := #[3, high, high, 2^128 - 1, 0, high]
  for wire in [Lean.toJson sites, Lean.toJson (α := Compiler.Package.FrameMasks) sites] do
    let saved : Compiler.Package.FrameMasks ← Lean.fromJson? (← Lean.Json.parse wire.compress)
    unless (show Array Nat from saved) == sites do throw "lost frame occupancy across a package boundary"

def ProgramTests.linking : IO Unit := do
  IO.ofExcept frameMasks
  callback
  IO.ofExcept compareKeys
  IO.ofExcept test
  IO.println "Specialized move, opaque declaration, literal and ordered key traversal passed"
