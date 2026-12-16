-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Publication
import Vive.Compiler.Correspondence
import Vive.Compiler.Correspondence.Selection
import Vive.Compiler.Entries
import Vive.Compiler.Package.Load
import Vive.Core.Typing
import Vive.JsonOutput
import Vive.Source.Module

open Vive Core Compiler.Correspondence

private def stdlib (names : List String) : Compiler.Package.SourceRequest :=
  {identity := "std@1", directory := "std", sources := [],
    logicalModules := some (names.map fun n => {name := n, sources := [n ++ ".vive"]})}

private def imported (dep : Compiler.Package.Admitted) : IO (List Lean.Json) := do
  return (← IO.ofExcept (Surface.Package.jsonPairs dep.sources.logical)).map Prod.snd

private def stdRoutes (names : List String) : List (String × String) :=
  names.map fun n => ("std." ++ n, "std@1/" ++ n)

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

private def testSnapshots : IO Unit := do
  let text := "type Counter = word
pub proc inc in x:Counter out?:word ok = out err =
  add out x 1
  return ok
end
pub fn next(x:Counter):word => inc(x)?"
  let (loaded,_) ← unit text
  for input in [{texts := loaded.texts}, {loaded.toFiles with preparedFrames := {}}] do
    let (source,p) ← admit input
    allClaims p (report source p)

  let dir ← IO.currentDir
  let request : Compiler.Package.SourceRequest :=
    {identity := "counter@1", directory := dir.toString, sources := ["source.vive"]}
  let capture := fun code => Compiler.Package.admitSources request [] []
    (some (.ofList [((dir / "source.vive").toString,code)]))
  let a ← capture text
  let changed ← capture ("\n" ++ text.replace "add out x 1" "add out x 2")
  let units := [a.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  let entry ← IO.ofExcept (Compiler.Entries.select p.procs "counter" "inc")
  allClaims p (reportPackage units [a,changed] p) [entry]
  let (g,named) ← IO.ofExcept (p.prepareRoots entry)
  let v ← IO.ofExcept (Selection.validate (Selection.packages units) p g named entry)
  if (Whole.certify (packageCatalog [changed,a] p units) v).isOk then
    throw (IO.userError "recovered a moved instruction body from the next image")

  let table ← capture "pub table inc u8\n  7 11\n"
  let units := [table.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  let (g,named) ← IO.ofExcept (p.prepareRoots entry)
  let rows := (reportPackage units [a,table] p).claims g named (← IO.ofExcept (g.procedure entry)) {}
  let some (.string "unsupported") := Compiler.ProofReport.verdict? "sourceTables" rows
    | throw (IO.userError "recovered a replaced table from the next image")

private def packaged (files : Source.Files) (name : String) : IO Unit := do
  let dir ← IO.currentDir
  let module : Surface.Package.ModuleSpec := {name := name,sources := ["source.vive"]}
  let request := {identity := "values@1",directory := dir.toString,sources := [],logicalModules := some [module] : Compiler.Package.SourceRequest}
  let a ← Compiler.Package.admitSources request [] [] (some (Std.HashMap.ofList files.texts))
  let units := [a.product.image]
  let linked ← IO.ofExcept (Compiler.Package.link units)
  allClaims linked (reportPackage units [a] linked)

private def testCoreBindings : IO Unit := do
  let text := "fn bump(x:word):word = core(out)
  add out x 1
  return ok
end
pub proc run(take x:word, dst?:word) -> x, dst ! x = core
  call bump x dst ?
  return ok
end
"
  let (files,p) ← unit text
  allClaims p (report files p)
  packaged files "bindings"
  let (edited,_) ← unit ((text.replace "take x" "edit x").replace "-> x, dst ! x" "-> dst")
  let (g,named) ← IO.ofExcept (p.prepareRoots "run")
  let rows := (report edited p).claims g named (← IO.ofExcept (g.procedure "run")) {}
  let some (.string "unsupported") := Compiler.ProofReport.verdict? "sourceOwnership" rows
    | throw (IO.userError "accepted an edit in place of a returned take")

private def expressions := "module example
pub fn add(val a:word, val b:word):word
  return a + b
pub fn sub(val a:word, val b:word):word
  return a - b
pub fn mul(val a:word, val b:word):word
  return a * b
pub fn remainder(val a:word, val b:word):word
  return a % b
pub fn shift(val a:word, val b:word):word
  return a << b
pub fn paint(edit lane:mutbytes, val value:word):word
  lane[0] = value
  return value
pub fn effect(edit lane:mutbytes, val x:word):word
  return paint(edit lane, x)? +% lane[0]?
"

private def testValues : IO Unit := do
  let chain := Framed.Collection.setTests (.lit 131071) 1 0 (List.range 131072)
  unless chain.eval #[] matches .ok 1 do
    throw (IO.userError "long membership chain missed its last key")
  let (files,p) ← unit expressions
  allClaims p (report files p)
  for (entry,original,edit) in [("add","a + b","a +% b"),("remainder","a % b","a / b"),
      ("effect","paint(edit lane, x)? +% lane[0]?","lane[0]? +% paint(edit lane, x)?")] do
    let (_,changed) ← unit (expressions.replace original edit)
    let source ← IO.ofExcept ((files.catalog p).retained entry)
    if (Frame.certify source p changed [] (← IO.ofExcept (changed.procedure entry))).isOk then
      throw (IO.userError s!"certified {edit} against {original}")
  packaged files "example"

private def testVariant : IO Unit := do
  let path := (← IO.currentDir) / "tests/integration/callable/reduce.vive"
  let (files,p) ← admit (← Source.load path)
  let (graph,named) ← IO.ofExcept (p.prepareRoots "dynamic_fold")
  let q ← IO.ofExcept (graph.procedure "dynamic_fold")
  proved ((report files p).claims graph named q {}) "sourceProgram"
  let text ← IO.FS.readFile path
  let edit := text.replace "Sum value:Total\n  Max value:Largest" "Max value:Largest\n  Sum value:Total"
  let changed := FileSource.of (← Source.load path [(path.toString,edit)])
  let rows := (report changed p).claims graph named q {}
  proved rows "sourceEvaluation"
  let some (.string "unsupported") := Compiler.ProofReport.verdict? "sourceProgram" rows
    | throw (IO.userError "accepted reordered arms inside an interface dispatcher")

private def testRetained : IO Unit := do
  let text := "codes Axis columns width:u8=0
  First
  Last width: 1

method service<T> deadlock_free in x:word ok = err =
pub proc read in x:word ok = err =
  locals mask:word
  tabulate u8 8
  locals saved:word
  set saved x
  set mask 7
  xor x saved mask
  return ok
end
bind service<word> read
pub proc keep<T> in x:T row:&word[Axis::Last + 1] ok = err =
  return ok
end
pub fn query<T>(x:&T):word => 1
namespace north
  fn offset(x:word):word => x + 7
namespace north_lane
  fn offset(x:word):word => x + 8
namespace north
  pub fn lane_read(x:word) -> out:word => offset(x)?
pub opaque record Count n:word derive zero(n: 7)
interface Read
  fn value(self:&Self):word
fn current(x:&Count):word => x.n
impl Read for Count
  value = current
pub fn selected(x:&Count):word
  Read_value := fn(v:&Count):word => 19
  return Read.value(x)?
type Ticket = owner
pub table decode u8
  4 5
pub map widen u8 u16be decode
frame Scratch spare:vacant
proc try_alloc in %Scratch.empty ok = err =
  owner.new spare 1 ?
  release spare
  return ok
end
pub proc relay in %Scratch.empty n:word a:Ticket b?:Ticket ok n b err n a
  eq n 1 ?
  call try_alloc ?
  move a b
  return ok
end"
  let (files,p) ← unit text
  let reader := report files p
  for entry in ["keep","query"] do
    let q ← IO.ofExcept (p.procedure entry)
    proved (reader.claims p [] q {}) "sourceContract"
  let prepare := p.prepareRoots
  let zero := "#`zero_5_Count"
  for entry in ["read","north_lane_read","selected","relay",zero,"decode","widen","Axis.width"] do
    let (graph,named) ← IO.ofExcept (prepare entry)
    let q ← IO.ofExcept (graph.procedure entry)
    let rows := reader.claims graph named q {}
    for key in ["sourceContract","sourceOwnership","sourceEvaluation","sourceProgram","sourceSafety"] do proved rows key
  -- Keep the same exported name and operand while selecting a different sibling.
  let moved := text.replace "namespace north\n  pub fn lane_read" "namespace north_lane\n  pub fn read"
  for (entry,edited) in [("north_lane_read",moved),
      ("selected",text.replace "Read.value(x)" "Read_value(x)"),
      ("read",text.replace "xor x saved mask" "add x saved mask"),(zero,text.replace "n: 7" "n: 9"),
      ("Axis.width",text.replace "width: 1" "width: 2"),
      ("decode",text.replace "4 5" "4 6"),("widen",text.replace "u16be" "u16le")] do
    let (changed,_) ← unit edited
    let (graph,named) ← IO.ofExcept (prepare entry)
    let q ← IO.ofExcept (graph.procedure entry)
    let rows := (report changed p).claims graph named q {}
    proved rows "sourceContract"
    for key in ["sourceEvaluation","sourceProgram"] do
      let some (.string "unsupported") := Compiler.ProofReport.verdict? key rows
        | throw (IO.userError s!"{key} accepted edited source in {entry}")
  let (graph,named) ← IO.ofExcept (prepare "read")
  let q ← IO.ofExcept (graph.procedure "read")
  let selected ← IO.ofExcept (Selection.validate reader.src p graph named q.decl.name)
  let wrong := {q with graph := SSA.physical #[.ret false]}
  let changed := Frame.withEntry graph wrong
  let some (.ok cert) := Physical.certify? reader.catalog wrong
    | throw (IO.userError "both exits should still retain x")
  if (Physical.body cert selected.context changed).isOk then
    throw (IO.userError "accepted the opposite ordinary return")
  let q ← IO.ofExcept (p.procedure "relay")
  let stale := {q with decl := {q.decl with no := ["n","b"]}}
  let some (.error _) := Physical.certify? reader.catalog stale
    | throw (IO.userError "the refusal mask now gives away the input")
  let none := Physical.certify? (packageCatalog [] p) q
    | throw (IO.userError "found a header without source")
  -- Both dispatch targets spell next. Only the literal operand belongs to the issuer.
  let dir ← IO.currentDir
  let file := dir / "source.vive"
  let issuer := "fn next(x:word):word => x + 7
pub family Routed(name,other)
  pub proc name in tag:word x:word y?:word ok = y err =
    dispatch tag in next other with x y -> done refused
    done: return ok
    refused: return err
  end"
  let caller := "import \"issuer.vive\" (Routed)\nfn next(x:word):word => x - 1\ninstantiate Routed(test,next)"
  let (files,p) ← admit (← Source.load file [(file.toString,caller),((dir / "issuer.vive").toString,issuer)])
  allClaims p (report files p) ["test"]
  for (path,entry) in [("examples/dispatch.vive","main"), ("bench/native/channel-status.vive","main"),
      ("tests/integration/place_values/values.vive","immediate_loan"), ("tests/integration/linked_calls/private-edit.vive","main")] do
    let (files,p) ← admit (← Source.load path)
    allClaims p (report files p) [entry]

private def testScalarOrder : IO Unit := do
  let body := "fn distance<T:integer>(val x:T):T => 5 - x
pub fn run(x:i16):i16 => distance(x)?"
  let (files,p) ← unit body
  allClaims p (report files p) ["run"]
  let (graph,names) ← IO.ofExcept (p.prepareRoots "run")
  let reverse : Instr → Instr
    | .step (.scalar dst (.integer op (.lit a) (.reg b))) y z =>
      .step (.scalar dst (.integer op (.reg b) (.lit a))) y z
    | ins => ins
  let procs := graph.procs.map fun q => Selection.physical q.decl (q.code.map reverse) q.cleanup q.occupancy
  if (Selection.validate (Selection.standalone p) p {graph with procs} names "run").isOk then
    throw (IO.userError "selected x - 5 for 5 - x")

private def frames := "module example
pub record Pair a:word b:word derive copy forget
pub fn loan(x:&Pair,y:&Pair) -> ref:&word@x
  return &x.a
pub fn give(take src:owner) -> dst:owner
  return move src
pub fn mul(a:word,b:word) -> result:word
  return a*b
pub proc take_if(n:word,a:owner,b?:owner) ok(n,b) err(n,a)
  if n == 0
    fail
  move(a,b)
  return
pub proc write(n:word,b:owner) ok(=) err(=)
  while 0 < n
    sub(n,n,1)
    owner.store(b,n,2)?
  return
"

private def testFrames : IO Unit := do
  let (files,p) ← unit frames
  allClaims p (report files p)
  let s ← IO.ofExcept ((files.catalog p).retained "loan")
  let (_,otherField) ← unit (frames.replace "&x.a" "&x.b")
  if (Frame.certify s p otherField [] (← IO.ofExcept (otherField.procedure "loan"))).isOk then
    throw (IO.userError "accepted a different field of the same type")
  let (_,otherRoot) ← unit ((frames.replace "@x" "@y").replace "&x.a" "&y.a")
  if (Frame.contract s (← IO.ofExcept (otherRoot.procedure "loan"))).isOk then
    throw (IO.userError "accepted a different loan parent")

private def wire := "module wire
fn checksum(src:bytes) -> sum:word
  return src[0]?
fn reply(edit dst:mutbytes, status:word)
  dst.u16le[@0] = status
  dst.u16le[@2] = 0
  dst.u64le[@4] = 0
pub fn respond(src:bytes, size:word, edit dst:mutbytes)
  expected := src.u32le[@size]?
  if try invoke checksum(src[0,size],crc)
    guard expected == crc
    invoke reply(dst,crc)?
  else
    fail
"

private def testCalls : IO Unit := do
  for path in ["tests/integration/tooling/entry.vive","tests/integration/typed_modules/mixed.vive"] do
    let (files,p) ← admit (← Source.load path)
    allClaims p (report files p)
  let (files,p) ← unit wire
  packaged files "wire"
  let s ← IO.ofExcept ((files.catalog p).retained "respond")
  for (original,edit) in [("src[0,size]","src[1,size]"),("expected == crc","expected != crc")] do
    let (_,changed) ← unit (wire.replace original edit)
    if (Frame.certify s p changed [] (← IO.ofExcept (changed.procedure "respond"))).isOk then
      throw (IO.userError s!"certified {edit} against {original}")

/-- Keep the entry and linked graph fixed. Reversing two effects or
    weakening a checked operation inside a private loop changes the
    program even though the root instructions still agree. -/
private def testTransitive : IO Unit := do
  let program := "module order
fn fill(edit b:mutbytes,n:word)
  for i in 0..n
    b[i] = 7
    b[i] = i + 1
pub fn run(edit b:mutbytes,n:word)
  invoke fill(b,n)?"
  let (files,p) ← unit program
  let (graph,named) ← IO.ofExcept (p.prepareRoots "run")
  let selected ← IO.ofExcept <| Selection.validate (Selection.standalone p) p graph named "run"
  discard <| IO.ofExcept (Whole.certify (files.catalog p) selected)
  for change in [program.replace "i + 1" "i +% 1",
      program.replace "b[i] = 7\n    b[i] = i + 1" "b[i] = i + 1\n    b[i] = 7"] do
    let (edited,_) ← unit change
    if (Whole.certify (edited.catalog p) selected).isOk then
      throw (IO.userError "accepted different effects in a called loop")

/-- Challenge the independent order and truth checks with the same
    nested edit. A missing snapshot and a reversed branch must each fail. -/
private def testEarlierRead : IO Unit := do
  let (files,p) ← unit "module order
fn tick(edit n:word) -> old:word
  old = n
  n = n +% 1
pub fn run(edit n:word) -> answer:word
  if n == tick(edit n)? && n != 2
    high := !(n <= 7)
    if high return 1
  low := 18446744073709551615 < 7
  return word(low)"
  let (graph,named) ← IO.ofExcept (p.prepareRoots "run")
  let q ← IO.ofExcept (graph.procedure "run")
  let source ← IO.ofExcept ((files.catalog p).retained "run")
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
  let next :: _ := rest | throw <| IO.userError "missing second predicate"
  let either := Frame.Route.result next.alternatives.yes test.alternatives.yes
  if decide (Frame.Predicate.Valid {test with alternatives := either} t.source) then
    throw <| IO.userError "evaluated the second predicate on the wrong branch"
  let some value := rest.find? (fun p => p.destination.isSome && p.operator == "<=")
    | throw <| IO.userError "missing comparison result"
  unless decide (Frame.Predicate.Valid value t.source) do
    throw <| IO.userError "failed to certify the unsigned comparison result"
  if decide (Frame.Predicate.Valid {value with negate := !value.negate} t.source) then
    throw <| IO.userError "accepted a reversed comparison result"

/-- The same physical slots do not establish the same group, and an
    unchanged outer call cannot justify a changed lexical worker. -/
private def testDeclarations : IO Unit := do
  let layout := "frame Counter n:word
proc next(%Counter)
  n +%= 1
"
  let (files,before) ← unit layout
  allClaims before (report files before)
  let original ← IO.ofExcept ((files.catalog before).retained "next")
  let (_,other) ← unit (layout.replace "Counter" "Index")
  if (Frame.contract original (← IO.ofExcept (other.procedure "next"))).isOk then
    throw (IO.userError "accepted a different frame brand")
  let body := "module captures
pub fn run(x:word) -> out:word
  f := fn() -> n:word
    return x + 1
  return f()?"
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
  let tables := "pub table sizes u8\n  3 4\n"
  let body := "import \"tables.vive\" (sizes)
table widths u8
  1 2
places: word
pub fn encode edit msg:mutbytes start -> tail
  at := start
  if start == 0
    at = msg.write(at, \"a\")?
  else
    at = msg.write(at, \"payload\")?
  size := sizes[start]
  width := widths[start]
  return at +% size +% width
"
  let request : Compiler.Package.SourceRequest :=
    {identity := "packets@1", directory := dir.toString, sources := ["encode.vive"]}
  let overlay := Std.HashMap.ofList [((dir / "tables.vive").toString,tables),((dir / "encode.vive").toString,body)]
  let a ← Compiler.Package.admitSources request [] [] (some overlay)
  let units := [a.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  let entry ← IO.ofExcept (Compiler.Entries.select p.procs "packets" "encode")
  allClaims p (reportPackage units [a] p) [entry]
  let edit := body.replace "write(at, \"payload\")" "write(0, \"payload\")"
  let changed ← Compiler.Package.admitSources request [] [] (some (overlay.insert (dir / "encode.vive").toString edit))
  let (g,named) ← IO.ofExcept (p.prepareRoots entry)
  let selected ← IO.ofExcept <| Selection.validate (Selection.packages units) p g named entry
  if (Whole.certify (packageCatalog [changed] p units) selected).isOk then
    throw (IO.userError "accepted a write at a different offset")

  let different := overlay.insert (dir / "tables.vive").toString (tables.replace "3 4" "3 5")
  let next ← Compiler.Package.admitSources request [] [] (some different)
  allClaims p (reportPackage units [a,next] p) [entry]
  if (Whole.certify (packageCatalog [next,a] p units) selected).isOk then
    throw (IO.userError "table header and payload came from different snapshots")

/-- The inner read names its byte layout and publishes its staged
    output only after successful access. Changing byte order must fail. -/
private def testLayout : IO Unit := do
  let src := "bytefields Header 6 count:u16be@4
fn read(data:bytes) -> n:word
  stage(results)
  bytes.read n data Header.count ?
  let extra:word
  set extra Header.extent
  return n +% extra
fn decode(data:bytes) -> out:word => read(data)?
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

/-- Keep the window fixed while changing the raw header. In a package,
    switch the child reversed by a generic worker in another module. -/
private def testSlices : IO Unit := do
  let dir ← IO.currentDir
  let path := dir / "spec/examples/storage-nested-split.vive"
  let (files,projected) ← admit (← Source.load path)
  let reader := report files projected
  let workers := projected.procs.filter (·.decl.sourceName == "inspect_grandchildren")
  allClaims projected reader (workers.map (·.decl.name))
  let src ← IO.FS.readFile path
  let edited ← Source.load path [(path.toString,src.replace "incoming" "item_in")]
  let tables := fileTables edited projected
  let stale := {reader.catalog with publisher := fun name => {reader.catalog.publisher name with tables}}
  for q in workers do
    if let some (.ok _) := Physical.certify? stale q then
      throw (IO.userError "accepted a different authored slot with the same cached window")
  let admit := fun (src : String) =>
    let request : Compiler.Package.SourceRequest :=
      {identity := "cuts@1", directory := dir.toString,sources := [],
        logicalModules := some [{name := "worker",sources := ["lib.vive"]}]}
    Compiler.Package.admitSources request [] [] (some (Std.HashMap.ofList [((dir / "lib.vive").toString,src)]))
  let child := "fn flip<T>(edit part:mutslice<T>, active:word)
  if active != 0
    slice.reverse part ?
pub fn change<T>(edit left right:mutslice<T>)
  flip(edit right, 1)?
"
  let dep ← admit child
  let caller := "import cuts.worker (change)
pub fn scan(edit data:buffer<word>, n:word)
  split.call(change<word>, data, n) ?
"
  let imports ← imported dep
  let req : Compiler.Package.SourceRequest := {
    identity := "user@1",directory := dir.toString,sources := ["scan.vive"]
    dependencyNames := some [("cuts.worker","cuts@1/worker")]
    logicalImports := some imports}
  let app ← Compiler.Package.admitSources req [dep.product.image] []
    (some (Std.HashMap.ofList [((dir / "scan.vive").toString,caller)]))
  let units := [app.product.image,dep.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  let entry ← IO.ofExcept (Compiler.Entries.select p.procs "cuts" "scan")
  let (graph,named) ← IO.ofExcept (p.prepareRoots entry)
  let selected ← IO.ofExcept <| Selection.validate (Selection.packages units) p graph named entry
  let whole ← IO.ofExcept (Whole.certify (packageCatalog [app,dep] p units) selected)
  discard <| IO.ofExcept (Framed.certify whole)
  let edited ← admit (child.replace "edit right, 1" "edit left, 1")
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

private def testLogical : IO Unit := do
  let body := "pub fn run(x:word):word
  return next(x)?
fn next(x:word):word
  return x +% 1
fn product<T:float>(x y:T):T
  return x * y
pub fn single(x y:f32):f32 => product(x, y)?
pub fn precise(x y:f64):f64 => product(x, y)?
pub fn change(edit x:word)
  x = run(x)?"
  let (files,p) ← unit body
  let entries (q : Checked) := (q.procs.filter (·.decl.params.isEmpty)).map (·.decl.name)
  allClaims p (report files p) (entries p)
  let request : Compiler.Package.SourceRequest :=
    {identity := "logical@1",directory := (← IO.currentDir).toString,sources := ["source.vive"]}
  let module : Surface.Package.ModuleSpec := {name := "logical",sources := request.sources}
  for spec in [request,{request with sources := [],logicalModules := some [module]}] do
    let a ← Compiler.Package.admitSources spec [] [] (some (Std.HashMap.ofList files.texts))
    let units := [a.product.image]
    let linked ← IO.ofExcept (Compiler.Package.link units)
    allClaims linked (reportPackage units [a] linked) (entries linked)
  let (graph,named) ← IO.ofExcept (p.prepareRoots "run")
  let selected ← IO.ofExcept <| Selection.validate (Selection.standalone p) p graph named "run"
  for edit in [body.replace "next(x)?" "x",body.replace "x +% 1" "x + 1"] do
    let (edited,_) ← unit edit
    if (Whole.certify (edited.catalog p) selected).isOk then
      throw (IO.userError "accepted a changed logical body")

/-- The first caller abbreviates an imported name in its own namespace.
    Both a logical and a labelled body call a private worker from another file in their module. -/
private def testPackageNames : IO Unit := do
  let search : Compiler.Package.SourceRequest := {
    identity := "std@1", directory := "std", sources := ["word_byte_search.vive"]}
  let packet : Compiler.Package.SourceRequest := {
    identity := "packets@1", directory := "tests/integration/packages/mixed", sources := []
    logicalModules := some [{
      name := "packet",«interface» := some "interface.vive"
      sources := ["reader.vive","client.vive","policy.vive"]}]}
  let client := (← IO.FS.realPath (packet.directory ++ "/client.vive")).toString
  let body := ((← IO.FS.readFile client).replace "call valid" "call read").replace "answer?:bool" "answer?:word"
  for (request,name) in [(search,"word_byte_window_find_pair"),(packet,"packet.valid")] do
    let overlay := if name == "packet.valid" then Std.HashMap.ofList [(client,body)] else {}
    let a ← Compiler.Package.admitSources request [] [] (some overlay)
    let units := [a.product.image]
    let p ← IO.ofExcept (Compiler.Package.link units)
    let some q := p.procs.find? (·.decl.sourceName == name) | throw (IO.userError name)
    let reader := reportPackage units [a] p
    allClaims p reader [q.decl.name]
    if name == "packet.valid" then
      let some impl := p.procs.find? (·.decl.sourceName == "packet.read") | throw (IO.userError "packet.read")
      let some caller := p.procs.find? (·.decl.sourceName == "packet.accept") | throw (IO.userError "packet.accept")
      allClaims p reader [impl.decl.name,caller.decl.name]
      let wrong := {impl with decl.takenInputs? := some ["input"]}
      unless Physical.certify? reader.catalog wrong matches some (.error _) do
        throw (IO.userError "accepted a different take list with the same physical exits")
      -- The admitted body still carries a cached frame after the interface is removed.
      let direct := a.sources.direct.erase "packets@1/interface.vive"
      let missing := packageCatalog [{a with sources.direct := direct}] p units
      unless Physical.certify? missing impl matches some (.error _) do
        throw (IO.userError "certified an implementation without its interface")

open C.Service.Runtime in
/-- Extract both payloads before comparing them so the frame can be freed. -/
private def readPublication (n : Nat) : Option Nat × Option Nat :=
  let f : Frame := {publication := {count := 1,first := some n}}
  match Publication.read f with
  | .ok (.returned _ result) => (result.publication.first,result.publication.observed)
  | _ => (none,none)

/-- Read the real KV packet format and its independently admitted standard
    library. The request decoder transfers a nested variant, and seal writes
    a header before borrowing the edited bytes to compute a checksum. -/
private def testJournal : IO Unit := do
  let names := ["crc32","byte_buffer","utf8"]
  let dep ← Compiler.Package.admitSources (stdlib names) [] []
  let imports ← imported dep
  let wire : Compiler.Package.SourceRequest := {
    identity := "wire@1",directory := "../examples/durable-kv/wire",sources := []
    logicalImports := some imports
    dependencyNames := some (stdRoutes names)
    logicalModules := some [{name := "wire",sources := ["wire.vive"]}]}
  let package ← Compiler.Package.admitSources wire [dep.product.image] [] (some {})
  let units := [package.product.image,dep.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  let entries := package.product.image.members.map (·.signature.name)
  allClaims p (reportPackage units [package] p) entries
  IO.println s!"Verified source, ownership and whole-program proofs on {entries.length} KV wire definitions"

private def testModes : IO Unit := do
  let body := "(a:word,b:word) -> result:word => a + b"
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
pub record Policy
method choose<P> in x:word dst?:word ok = dst err =
proc first in x:word dst?:word ok = dst err =
  add dst x 9
  return ok
end
proc second in x:word dst?:word ok = dst err =
  add dst x 9
  return ok
end
bind choose<Policy> first
pub proc relay<P> in x:word dst?:word ok = dst err =
  call choose<P> x dst ?
  return ok
end
"

private def caller := "
pub proc use in x:word dst?:word ok = dst err =
  call relay<Policy> x dst ?
  return ok
end
"

private def build (src file : String) : Result (List Compiler.Package.Unit × Checked) := do
  let lib ← Compiler.Package.admit {package := "lib@1"} [← Source.parse src (some file)] [] {}
  let app ← Compiler.Package.admit {package := "client@1"} [← Source.parse caller (some "client@1/client.vive")] [lib.image] {}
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
  let names := ["os","byte_io","byte_buffer","path"]
  let std ← Compiler.Package.admitSources (stdlib names) [] []
  let imports ← imported std
  let platform ← Compiler.Package.admitSources
    {logicalImports := some imports,
     identity := "ostest@1",directory := "tests/integration/packages/platform",sources := ["lib.vive"],
      dependencyNames := some (stdRoutes names)}
    [std.product.image] []
  let units := [std.product.image,platform.product.image]
  let linked ← IO.ofExcept (Compiler.Package.link units)
  let entry ← IO.ofExcept (Compiler.Entries.select linked.procs "platform" "test_io")
  let (graph,names) ← IO.ofExcept (linked.prepareRoots entry)
  let selected ← IO.ofExcept (Selection.validate (Selection.packages units) linked graph names entry)
  let whole ← IO.ofExcept (Whole.certify (packageCatalog [std,platform] linked units) selected)
  discard <| IO.ofExcept (Scheduling.certify whole.meaning graph entry)

def ProgramTests.correspondence : IO Unit := do
  testPlatformClock
  testValues
  testVariant
  testSnapshots
  testCoreBindings
  testRetained
  testScalarOrder
  testFrames
  testCalls
  testTransitive
  testEarlierRead
  testDeclarations
  testPacket
  testLayout
  testMappedWindows
  testProvider
  testLogical
  testPackageNames
  testSlices
  testModes
  testFieldActual
  testJournal
  for n in [1:4] do
    unless readPublication n == (some n,some n) do
      throw (IO.userError "reading the publication lost its first payload")
  IO.ofExcept testTargets
  IO.println "Source arithmetic, effect order, frame ownership, package selection and relocation passed"
