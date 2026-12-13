-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence
import Vive.Compiler.Correspondence.Selection
import Vive.Compiler.Package.Load
import Vive.Core.Typing
import Vive.JsonOutput
import Vive.Source.Module

open Vive Core Compiler.Correspondence

private def admit (files : Source.Files) : IO (FileSource × Checked) := do
  let src := FileSource.of files
  return (src,← IO.ofExcept src.check)

private def unit (source : String) : IO (FileSource × Checked) := do
  let file := (← IO.currentDir) / "source.vive"
  admit (← Source.load file [(file.toString,source)])

private def proved (rows : List (String × JsonOutput.Value)) (key : String) : IO Unit := do
  let some (.object row) := rows.lookup key | throw <| IO.userError s!"missing {key}"
  let some (.string "proved") := row.lookup "status"
    | throw <| IO.userError (JsonOutput.Value.object row).compress

private def allClaims (p : Checked) (query : Compiler.Correspondence.Reader)
    (entries : List String := p.procs.map (·.decl.name)) : IO Unit := do
  let prepare := p.prepareRoots
  for entry in entries do
    let (g,named) ← IO.ofExcept (prepare entry)
    let root ← IO.ofExcept (g.procedure entry)
    let claims := query.claims g named root {}
    for key in ["sourceEvaluation","sourceOwnership","selectedLink","sourceProgram"] do proved claims key

private def packaged (files : Source.Files) (name : String) : IO Unit := do
  let dir ← IO.currentDir
  let module : Surface.Package.ModuleSpec := {name := name,surface := some ["source.vive"]}
  let request := {identity := "values@1",directory := dir.toString,sources := [],logicalModules := some [module] : Compiler.Package.SourceRequest}
  let a ← Compiler.Package.admitSources request [] [] (some (Std.HashMap.ofList files.texts))
  let units := [a.product.image]
  let linked ← IO.ofExcept (Compiler.Package.link units)
  allClaims linked (reportPackage units [a] linked)

private def expressions := "module example;
pub domain Word = 0..18446744073709551615;
pub add(a:Word,b:Word)->Word { return a+b; }
pub sub(a:Word,b:Word)->Word { return a-b; }
pub mul(a:Word,b:Word)->Word { return a*b; }
pub remainder(a:Word,b:Word)->Word { return a%b; }
pub shift(a:Word,b:Word)->Word { return a << b; }
pub paint(edit lane:Bytes,value:Word)->Word { lane[0]=value; return value; }
pub effect(edit lane:Bytes,x:Word)->Word { return paint(lane,x) +% Word(lane[0]); }
"

private def testValues : IO Unit := do
  let (files,p) ← unit expressions
  allClaims p (report files p)
  for (entry,original,edit) in [("add","a+b","a+%b"),("remainder","a%b","a/b"),
      ("effect","paint(lane,x) +% Word(lane[0])","Word(lane[0]) +% paint(lane,x)")] do
    let (_,changed) ← unit (expressions.replace original edit)
    let .value source ← IO.ofExcept ((files.catalog p).retained entry) | throw (IO.userError entry)
    if (Expression.certify source (← IO.ofExcept (changed.procedure entry))).isOk then
      throw (IO.userError s!"certified {edit} against {original}")
  packaged files "example"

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
  let .framed s ← IO.ofExcept ((files.catalog p).retained "loan") | throw (IO.userError "missing loan")
  let (_,otherField) ← unit (frames.replace "&x.a" "&x.b")
  if (Frame.certify s p otherField [] (← IO.ofExcept (otherField.procedure "loan"))).isOk then
    throw (IO.userError "accepted a different field of the same type")
  let (_,otherRoot) ← unit ((frames.replace "@x" "@y").replace "&x.a" "&y.a")
  if (Frame.contract s (← IO.ofExcept (otherRoot.procedure "loan"))).isOk then
    throw (IO.userError "accepted a different loan parent")

private def wire := "module wire;
fn checksum(src:bytes) -> sum:word { return src[0]?; }
fn reply(edit dst:mutbytes, status:word) {
  dst.u16le[0] = status;
  dst.u16le[@2] = 0;
  dst.u64le[@4] = 0;
}
pub fn respond(src:bytes, size:word, edit dst:mutbytes) {
  expected = src.u32le[@size]?;
  if try checksum(src[0,size],crc) {
    guard expected == crc;
    invoke reply(dst,crc)?;
  } else {
    fail;
  }
}
"

private def testCalls : IO Unit := do
  for path in ["tests/integration/tooling/entry.vive","tests/integration/typed_modules/mixed.vive"] do
    let (files,p) ← admit (← Source.load path)
    allClaims p (report files p)
  let (files,p) ← unit wire
  packaged files "wire"
  let .framed s ← IO.ofExcept ((files.catalog p).retained "respond") | throw (IO.userError "missing respond")
  for (original,edit) in [("src[0,size]","src[1,size]"),("expected == crc","expected != crc")] do
    let (_,changed) ← unit (wire.replace original edit)
    if (Frame.certify s p changed [] (← IO.ofExcept (changed.procedure "respond"))).isOk then
      throw (IO.userError s!"certified {edit} against {original}")

/-- Keep the entry and linked graph fixed. Reversing two effects or
    weakening a checked operation inside a private loop changes the
    program even though the root instructions still agree. -/
private def testTransitive : IO Unit := do
  let program := "module order;
fn fill(edit b:mutbytes,n:word) {
  for i in 0..n { b[i] = 7; b[i] = i + 1; }
}
pub fn run(edit b:mutbytes,n:word) { invoke fill(b,n)?; }"
  let (files,p) ← unit program
  let (graph,named) ← IO.ofExcept (p.prepareRoots "run")
  let selected ← IO.ofExcept <| Selection.validate (Selection.standalone p) p graph named "run"
  discard <| IO.ofExcept (Whole.certify (files.catalog p) selected)
  for change in [program.replace "i + 1" "i +% 1",
      program.replace "b[i] = 7; b[i] = i + 1;" "b[i] = i + 1; b[i] = 7;"] do
    let (edited,_) ← unit change
    if (Whole.certify (edited.catalog p) selected).isOk then
      throw (IO.userError "accepted different effects in a called loop")

/-- Challenge the independent order and truth checks with the same
    nested edit. A missing snapshot and a reversed branch must each fail. -/
private def testEarlierRead : IO Unit := do
  let (files,p) ← unit "module order;
fn tick(edit n:word) -> old:word { old = n; n = n +% 1; }
pub fn run(edit n:word) -> answer:word {
  if n == tick(edit n)? && n != 2 { return 1; }
  return 0;
}"
  let (graph,named) ← IO.ofExcept (p.prepareRoots "run")
  let q ← IO.ofExcept (graph.procedure "run")
  let .framed source ← IO.ofExcept ((files.catalog p).retained "run") | throw <| IO.userError "missing source"
  let t ← IO.ofExcept (Frame.translate source (Frame.simple p graph named) graph q)
  let [r] := t.script.reads | throw <| IO.userError "missing first operand"
  let test :: rest := t.script.predicates | throw <| IO.userError "missing predicate"
  let some (.effect (.cmp cmp _ right) edge) := t.script.forms[test.site]?
    | throw <| IO.userError "missing comparison"
  let broken := {t.script with
    forms := t.script.forms.set! test.site (.effect (.cmp cmp (.reg r.place) right) edge)
    predicates := {test with left := .reg r.place} :: rest, reads := [{r with saved := r.place}]}
  let ctx := Frame.simple p graph named
  let changed ← IO.ofExcept (broken.interpret ctx graph)
  -- Both streams now read the changed place, so ordinary instruction
  -- agreement alone would approve the erroneous lowering.
  let replay : Frame.Order.Program := ⟨broken,ctx,graph,← IO.ofExcept (broken.schedule ctx graph)⟩
  discard <| IO.ofExcept (Frame.Order.certify replay changed)
  if (Frame.certifyCommands ctx graph changed (.ok broken)).isOk then
    throw <| IO.userError "allowed a comparison to read the changed word"
  if decide (Frame.Predicate.Valid {test with negate := true} t.source) then
    throw <| IO.userError "accepted the opposite comparison"
  let .both rhs outer := test.alternatives | throw <| IO.userError "missing conjunction"
  if decide (Frame.Predicate.Valid {test with alternatives := .either rhs outer} t.source) then
    throw <| IO.userError "evaluated the second predicate on the wrong branch"

/-- The same physical slots do not establish the same group, and an
    unchanged outer call cannot justify a changed lexical worker. -/
private def testDeclarations : IO Unit := do
  let layout := "frame Counter n:word
end
fn next(%Counter)
  n +%= 1
"
  let (files,before) ← unit layout
  allClaims before (report files before)
  let .framed original ← IO.ofExcept ((files.catalog before).retained "next") | throw (IO.userError "missing frame")
  let (_,other) ← unit (layout.replace "Counter" "Index")
  if (Frame.contract original (← IO.ofExcept (other.procedure "next"))).isOk then
    throw (IO.userError "accepted a different frame brand")
  let body := "module captures;
pub fn run(x:word) -> out:word {
  let f = fn() -> n:word { return x + 1; };
  return f()?;
}"
  let (files,p) ← unit body
  let (g,named) ← IO.ofExcept (p.prepareRoots "run")
  let selected ← IO.ofExcept <| Selection.validate (Selection.standalone p) p g named "run"
  discard <| IO.ofExcept (Whole.certify (files.catalog p) selected)
  packaged files "captures"

  let (edited,_) ← unit (body.replace "x + 1" "x +% 1")
  if (Whole.certify (edited.catalog p) selected).isOk then
    throw (IO.userError "accepted a changed captured computation")

/-- The original offset remains available through either branch of the
    write. Both indexed names belong to this file's lexical environment. -/
private def testPacket : IO Unit := do
  let dir ← IO.currentDir
  let tables := "table sizes u8\n  3 4\nend\n"
  let body := "import tables.vive
private table widths u8
  1 2
end
places: word
fn encode edit msg:mutbytes start -> tail
  at = start
  if start == 0
    at = msg.write(at, \"a\")?
  else
    at = msg.write(at, \"payload\")?
  size = sizes[start]
  width = widths[start]
  return at +% size +% width
"
  let request : Compiler.Package.SourceRequest :=
    {identity := "packets@1", directory := dir.toString, sources := ["encode.vive"]}
  let overlay := Std.HashMap.ofList [((dir / "tables.vive").toString,tables),((dir / "encode.vive").toString,body)]
  let a ← Compiler.Package.admitSources request [] [] (some overlay)
  let units := [a.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  allClaims p (reportPackage units [a] p) ["encode"]
  let edit := body.replace "write(at, \"payload\")" "write(0, \"payload\")"
  let changed ← Compiler.Package.admitSources request [] [] (some (overlay.insert (dir / "encode.vive").toString edit))
  let (g,named) ← IO.ofExcept (p.prepareRoots "encode")
  let selected ← IO.ofExcept <| Selection.validate (Selection.packages units) p g named "encode"
  if (Whole.certify (packageCatalog [changed] p units) selected).isOk then
    throw (IO.userError "accepted a write at a different offset")

/-- The inner read names its byte layout and publishes its staged
    output only after successful access. Changing byte order must fail. -/
private def testLayout : IO Unit := do
  let src := "bytefields Header 6 count:u16be@4
private fn read(data:bytes) -> n:word
  stage(results)
  bytes.read n data Header.count ?
  set extra Header.extent
  return n +% extra
fn decode(data:bytes) -> out:word = read(data)?
"
  let (files,p) ← unit src
  allClaims p (report files p) ["decode"]
  let (graph,named) ← IO.ofExcept (p.prepareRoots "decode")
  let selected ← IO.ofExcept <| Selection.validate (Selection.standalone p) p graph named "decode"
  let (edited,_) ← unit (src.replace "u16be" "u16le")
  if (Whole.certify (edited.catalog p) selected).isOk then
    throw (IO.userError "accepted a different byte order")

private def testMappedWindows : IO Unit := do
  let (files,p) ← admit (← Source.load "std/byte_copy.vive")
  let (graph,named) ← IO.ofExcept (p.prepareRoots "byte_copy_range")
  let root ← IO.ofExcept (graph.procedure "byte_copy_range")
  proved ((report files p).claims graph named root {}) "sourceFramed"

/-- Keep the caller and the wrapper fixed while switching which child
    of the split is reversed by a generic worker in another package. -/
private def testSlices : IO Unit := do
  let dir ← IO.currentDir
  let admit := fun name src deps =>
    let request : Compiler.Package.SourceRequest :=
      {identity := name, directory := dir.toString,sources := ["lib.vive"]}
    Compiler.Package.admitSources request deps [] (some (Std.HashMap.ofList [((dir / "lib.vive").toString,src)]))
  let child := "private fn flip<T>(edit part:mutslice<T>, active:word)
  if active
    slice.reverse part ?
fn change<T>(edit left right:mutslice<T>)
  flip(edit right, 1)?
"
  let dep ← admit "cuts@1" child []
  let caller := "fn scan(edit data:buffer<word>, n:word)
  split.call(change<word>, data, n) ?
"
  let app ← admit "user@1" caller [dep.product.image]
  let units := [app.product.image,dep.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  let (graph,named) ← IO.ofExcept (p.prepareRoots "scan")
  let selected ← IO.ofExcept <| Selection.validate (Selection.packages units) p graph named "scan"
  let whole ← IO.ofExcept (Whole.certify (packageCatalog [app,dep] p units) selected)
  discard <| IO.ofExcept (Framed.certify whole)
  let edited ← admit "cuts@1" (child.replace "edit right, 1" "edit left, 1") []
  if (Whole.certify (packageCatalog [app,edited] p units) selected).isOk then
    throw (IO.userError "accepted an edit on the other exclusive child")

/-- A declared external body is a boundary. Its symbol and callback
    still come from the retained header, including its type arguments. -/
private def testProvider : IO Unit := do
  let path := (← IO.currentDir) / "tests/integration/objects/generic.vive"
  let text ← IO.FS.readFile path
  let (files,input) ← admit (← Source.load path)
  let (graph,named) ← IO.ofExcept (input.prepareRoots "visit_one")
  let sel ← IO.ofExcept <| Selection.validate (Selection.standalone input) input graph named "visit_one"
  discard <| IO.ofExcept (Whole.certify (files.catalog input) sel)
  let edited ← Source.load path [(path.toString,text.replace "visit_cell" "another_provider")]
  if (Whole.certify (fileCatalog edited input) sel).isOk then
    throw (IO.userError "accepted a changed foreign symbol")

private def testEmbedded : IO Unit := do
  let body := "proc run in val x:word answer?:word ok = answer err =
  surface {
    return next(x);
  }
end
private proc next in val x:word answer?:word ok = answer err =
  surface frame {
    answer = x +% 1;
    return ok;
  }
end
private proc product<T:float> in x:T y:T out?:T ok = out err =
  surface frame {
    fp.mul(out, x, y);
    return ok;
  }
end
proc change in x:word ok = err =
  surface -> x {
    return run(x);
  }
end"
  let (files,p) ← unit body
  allClaims p (report files p)
  let request : Compiler.Package.SourceRequest :=
    {identity := "embedded@1",directory := (← IO.currentDir).toString,sources := ["source.vive"]}
  let module : Surface.Package.ModuleSpec := {name := "embedded",core := some request.sources}
  for spec in [request,{request with sources := [],logicalModules := some [module]}] do
    let a ← Compiler.Package.admitSources spec [] [] (some (Std.HashMap.ofList files.texts))
    let units := [a.product.image]
    let linked ← IO.ofExcept (Compiler.Package.link units)
    allClaims linked (reportPackage units [a] linked)
  let (graph,named) ← IO.ofExcept (p.prepareRoots "run")
  let selected ← IO.ofExcept <| Selection.validate (Selection.standalone p) p graph named "run"
  for edit in [body.replace "next(x)" "x",body.replace "x +% 1" "x + 1"] do
    let (edited,_) ← unit edit
    if (Whole.certify (edited.catalog p) selected).isOk then
      throw (IO.userError "accepted a changed embedded body")

/-- The first caller abbreviates an imported name in its own namespace.
    The second calls a private implementation in the same logical module. -/
private def testPackageNames : IO Unit := do
  let search : Compiler.Package.SourceRequest := {
    identity := "std@1", directory := "std", sources := ["word_byte_search.vive"]}
  let packet : Compiler.Package.SourceRequest := {
    identity := "packets@1", directory := "tests/integration/packages/mixed", sources := []
    logicalModules := some [{
      name := "packet",«interface» := some "interface.vive"
      core := some ["reader.vive","client.vive"],surface := some ["policy.vive"]}]}
  for (request,name) in [(search,"word_byte_window_find_pair"),(packet,"packet.valid")] do
    let a ← Compiler.Package.admitSources request [] [] (some {})
    let units := [a.product.image]
    let p ← IO.ofExcept (Compiler.Package.link units)
    let some q := p.procs.find? (·.decl.sourceName == name) | throw (IO.userError name)
    allClaims p (reportPackage units [a] p) [q.decl.name]

/-- Read the real KV packet format and its independently admitted standard
    library. The request decoder transfers a nested variant, and seal writes
    a header before borrowing the edited bytes to compute a checksum. -/
private def testJournal : IO Unit := do
  let std : Compiler.Package.SourceRequest := {
    identity := "std@1",directory := "std",sources := ["crc32.vive","byte_buffer.vive","utf8.vive"]}
  let dep ← Compiler.Package.admitSources std [] []
  let wire : Compiler.Package.SourceRequest := {
    identity := "wire@1",directory := "../examples/durable-kv/wire",sources := []
    logicalModules := some [{name := "wire",surface := some ["wire.vive"]}]}
  let package ← Compiler.Package.admitSources wire [dep.product.image] [] (some {})
  let units := [package.product.image,dep.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  let entries := package.product.image.members.map (·.signature.name)
  allClaims p (reportPackage units [package] p) entries
  IO.println s!"Verified source, ownership and whole-program proofs on {entries.length} KV wire definitions"

private def testModes : IO Unit := do
  let body := "(a:word,b:word) -> result:word = a + b"
  let (files,before) ← unit ("arithmetic wrapping\nfn plus " ++ body)
  allClaims before (report files before)
  let target := (← IO.currentDir) / "moved.vive"
  for pinned in [true,false] do
    let mode := if pinned then "[wrapping]" else ""
    let contents := "arithmetic checked\nfn plus " ++ mode ++ body
    let (files,after) ← admit (← Source.load target [(target.toString,contents)])
    allClaims after (report files after)
    if (Move.certify before after id "plus").isOk != pinned then
      throw (IO.userError "moving the helper must preserve its resolved word arithmetic")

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
  let lib ← Compiler.Package.admit "lib@1" [← Source.parse src (some file)] [] {}
  let app ← Compiler.Package.admit "client@1" [← Source.parse caller (some "client@1/client.vive")] [lib.image] {}
  let units := [lib.image,app.image]
  return (units,← Compiler.Package.link units)

/-- Rechecking the generic call must preserve the checked field partition. -/
private def testFieldActual : IO Unit := do
  let (_,p) ← unit "record Item count:word
proc replace<T> in old:T fresh:T ok old err =
  drop old
  move fresh old
  return ok
end
proc fill in item:Item n:word ok item err =
  call replace<word> item.count n ?
  return ok
end"
  let (g,named) ← IO.ofExcept (p.prepareRoots "fill")
  discard <| IO.ofExcept ((Typing.certify g "fill").mapError (·.reason))
  discard <| IO.ofExcept (Selection.certify (Selection.standalone p) p g named "fill")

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

-- The generic zero-filled buffer forces reification of the caller's
-- octet-loan cleanup. Each cleanup edge keeps its original tick.
private def testPlatformClock : IO Unit := do
  let std ← Compiler.Package.admitSources
    {identity := "std@1",directory := "std",sources := ["os.vive","byte_io.vive"]} [] []
  let platform ← Compiler.Package.admitSources
    {identity := "ostest@1",directory := "tests/integration/packages/platform",sources := ["lib.vive"]}
    [std.product.image] []
  let units := [std.product.image,platform.product.image]
  let linked ← IO.ofExcept (Compiler.Package.link units)
  let (graph,names) ← IO.ofExcept (linked.prepareRoots "test_io")
  let selected ← IO.ofExcept (Selection.validate (Selection.packages units) linked graph names "test_io")
  let whole ← IO.ofExcept (Whole.certify (packageCatalog [std,platform] linked units) selected)
  discard <| IO.ofExcept (Scheduling.certify whole.meaning graph "test_io")

def ProgramTests.correspondence : IO Unit := do
  testPlatformClock
  testValues
  testFrames
  testCalls
  testTransitive
  testEarlierRead
  testDeclarations
  testPacket
  testLayout
  testMappedWindows
  testProvider
  testEmbedded
  testPackageNames
  testSlices
  testModes
  testFieldActual
  testJournal
  IO.ofExcept testTargets
  IO.println "Source arithmetic, effect order, frame ownership, package selection and relocation passed"
