-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence

open Vive Core Compiler.Correspondence

private def unit (source : String) : IO (Source.Files × Checked) := do
  let file := (← IO.currentDir) / "source.vive"
  let files ← Source.load file [(file.toString,source)]
  return (files,← IO.ofExcept (Compiler.fromFiles files))

private def proved (rows : List (String × JsonOutput.Value)) (key : String) : IO Unit := do
  let some (.object row) := rows.lookup key | throw <| IO.userError s!"missing {key}"
  let some (.string "proved") := row.lookup "status"
    | throw <| IO.userError (JsonOutput.Value.object row).compress

private def allClaims (p : Checked) (query : Checked → Selection.Names → String → List (String × JsonOutput.Value)) : IO Unit := do
  for q in p.procs do
    let entry := q.decl.name
    let (g,named) ← IO.ofExcept (p.prepareRoots entry)
    let claims := query g named entry
    for key in ["sourceEvaluation","sourceOwnership","selectedLink"] do proved claims key

private def expressions := "module example;
pub domain Word = 0..18446744073709551615;
pub add(a:Word,b:Word)->Word { return a+b; }
pub sub(a:Word,b:Word)->Word { return a-b; }
pub mul(a:Word,b:Word)->Word { return a*b; }
pub paint(edit lane:Bytes,value:Word)->Word { lane[0]=value; return value; }
pub effect(edit lane:Bytes,x:Word)->Word { return paint(lane,x) +% Word(lane[0]); }
"

private def testValues : IO Unit := do
  let (files,p) ← unit expressions
  allClaims p (report files p)
  for (entry,original,edit) in [("add","a+b","a+%b"),
      ("effect","paint(lane,x) +% Word(lane[0])","Word(lane[0]) +% paint(lane,x)")] do
    let (_,changed) ← unit (expressions.replace original edit)
    let .value source ← IO.ofExcept (fileSources files p entry) | throw (IO.userError entry)
    if (Expression.certify source (← IO.ofExcept (changed.procedure entry))).isOk then
      throw (IO.userError s!"certified {edit} against {original}")
  let dir ← IO.currentDir
  let module : Surface.Package.ModuleSpec := {name := "example",surface := some ["source.vive"]}
  let request := {identity := "values@1",directory := dir.toString,sources := [],logicalModules := some [module] : Compiler.Package.SourceRequest}
  let a ← Compiler.Package.admitSources request [] [] (some (Std.HashMap.ofList files.texts))
  let units := [a.product.image]
  let linked ← IO.ofExcept (Compiler.Package.link units)
  allClaims linked (reportPackage units [a] linked)

private def frames := "module example;
pub record Pair { a:word; b:word; }
pub fn loan(x:ref<Pair>,y:ref<Pair>) -> ref:ref<word>@x { return &x.a; }
pub fn give(take src:owner) -> dst:owner { return move src; }
pub fn mul(a:word,b:word) -> result:word { return a*b; }
pub proc take_if(n:word,a:owner,b?:owner) ok(n,b) err(n,a) {
  if n == 0 { return err; }
  move(a,b);
  return ok;
}
pub proc write(n:word,b:owner) ok(=) err(=) {
  while 0 < n { sub(n,n,1); owner.store(b,n,2)?; }
  return ok;
}
"

private def testFrames : IO Unit := do
  let (files,p) ← unit frames
  allClaims p (report files p)
  let .framed s ← IO.ofExcept (fileSources files p "loan") | throw (IO.userError "missing loan")
  let (_,otherField) ← unit (frames.replace "&x.a" "&x.b")
  if (Frame.certify s p otherField [] (← IO.ofExcept (otherField.procedure "loan"))).isOk then
    throw (IO.userError "accepted a different field of the same type")
  let (_,otherRoot) ← unit ((frames.replace "@x" "@y").replace "&x.a" "&y.a")
  if (Frame.contract s (← IO.ofExcept (otherRoot.procedure "loan"))).isOk then
    throw (IO.userError "accepted a different loan parent")

private def providers := "
record Policy
method choose<P> in x:word dst?:word ok = dst err =
private proc first in x:word dst?:word ok = dst err =
  add dst x 9
  return ok
end
private proc second in x:word dst?:word ok = dst err =
  add dst x 9
  return ok
end
bind choose<Policy> first
proc relay<P> in x:word dst?:word ok = dst err =
  call choose<P> x dst ?
  return ok
end
"

private def caller := "
proc use in x:word dst?:word ok = dst err =
  call relay<Policy> x dst ?
  return ok
end
"

private def build (src file : String) : Result (List Compiler.Package.Unit × Checked) := do
  let lib ← Compiler.Package.admit "lib@1" [← Source.parse src (some file)] [] []
  let app ← Compiler.Package.admit "client@1" [← Source.parse caller (some "client@1/client.vive")] [lib.image] []
  let units := [lib.image,app.image]
  return (units,← Compiler.Package.link units)

private def testTargets : Result Unit := do
  let (units,before) ← build providers "lib@1/old.vive"
  let (g,named) ← before.prepareRoots "use"
  discard <| Selection.certify (Selection.packages units) before g named "use"
  let (_,moved) ← build providers "lib@1/new.vive"
  discard <| Move.certify before moved (fun n => n.replace "@lib@1/old.vive" "@lib@1/new.vive") "use"
  -- Both implementations have identical instructions and types. Swapping
  -- the selected nominal binding still changes the callee's identity.
  let (_,swapped) ← build (providers.replace "> first" "> second") "lib@1/old.vive"
  if (Move.certify before swapped id "use").isOk then throw "accepted a changed method"
  let (g,named) ← swapped.prepareRoots "use"
  if (Selection.certify (Selection.packages units) swapped g named "use").isOk then
    throw "accepted a linked method that disagrees with its input unit"
  let (_,different) ← build (providers.replace "add dst x 9" "add dst x 8") "lib@1/old.vive"
  let (g,named) ← different.prepareRoots "use"
  if (Selection.certify (Selection.packages units) different g named "use").isOk then
    throw "accepted a changed implementation under the same symbol"

def main : IO Unit := do
  testValues
  testFrames
  IO.ofExcept testTargets
  IO.println "Source arithmetic, effect order, frame ownership, package selection and relocation passed"
