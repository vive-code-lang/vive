-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Certificate
import Vive.Compiler.Correspondence.ResidentEdit.Source
import Vive.Compiler.Correspondence.Scheduling
import Vive.Compiler.Correspondence.Sources.Packages
import Vive.Compiler.Correspondence.Tasks.Observe.Certificate
import Vive.Compiler.Correspondence.Tasks.Ordinary.Certificate
import Vive.Compiler.Coverage.Load
import Vive.Compiler.Package.Load
import Vive.Compiler.ValueABI
import Vive.Core.Reference.Host
import Vive.Core.Typing

open Vive Core Compiler.Correspondence

-- A standalone source retains the import alias but has no provider unit.
#guard match Source.parse "module client;
import missing as p;
pub record R { x:p.T; }
pub echo(x:R)->R { return x; }" (some "client.vive") with
  | .error msg => msg.startsWith "client.vive:3:18: S_IMPORT:"
  | .ok _ => false

-- The parenthesized right operand of a shift follows a single
-- comparison opener. Both operators belong to the expression.
#guard (Source.parse "fn less(x:word, y:word, z:word) -> r:bool
  return x < y >> (z)
" (some "shift.vive")).isOk

#guard (Source.parse "fn id<T>(x:T) -> r:T
  return x
fn run(x:ref<word>) -> r:ref<word>
  return id<ref<word>>(x)
" (some "nested.vive")).isOk

private def unit (source : String) : IO (Source.Files × Checked) := do
  let file := (← IO.currentDir) / "source.vive"
  let files ← Source.load file [(file.toString,source)]
  return (files,← IO.ofExcept (Compiler.fromFiles files))

private def source := "module mixed;
pub domain Word = 0..18446744073709551615;
pub domain Width = 0..255;
upper[T](a:T,b:T)->T { if a<b { return b; } return a; }
pub compute(x:Word,limit:Word)->Word {
  bound := upper(x,limit);
  saved := x;
  while x < bound { x = plus(x); }
  if x == 0 { return; }
  if x == limit && !(saved == 1) { answer := x + plus(x); return answer; }
  return saved;
}
pub tiny(x:Width,y:Width) -> Width { return upper(x,y); }
fn plus(x:word) -> y:word = x +% 1;
pub fn root(x:word,y:word) -> answer:word { invoke compute(x,y,answer)?; }
"

private def mixed : IO Unit := do
  let (files,p) ← unit source
  let (g,named) ← IO.ofExcept (p.prepareRoots "root")
  let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g named "root")
  let cert ← IO.ofExcept (Whole.certify (fileCatalog files p) v)
  let .ok (some (.value c)) := fileCatalog files p "compute" | throw (IO.userError "missing compute")
  let q ← IO.ofExcept (g.procedure "compute")
  let e ← IO.ofExcept (Values.translate c v.context g q)
  if e.checked.script.calculations.isEmpty || e.checked.script.reads.isEmpty ||
      e.checked.script.predicates.length != 4 then throw (IO.userError "missing source operations")
  IO.println s!"mixed workers {(cert.members.map (·.proc.decl.name))}"
  for (original,changed) in [("if a<b","if a>b"),("return saved","return x"),
      ("return;","return 0;"),("x +% 1","x + 1")] do
    let (edited,_) ← unit (source.replace original changed)
    if (Whole.certify (fileCatalog edited p) v).isOk then
      throw (IO.userError s!"wrong behavior after replacing '{original}' with '{changed}'")

/-- Selecting a different implementation of the same signature must
    change the evidence read for both value and place entries. -/
private def mixedProvider : IO Unit := do
  let dir : System.FilePath := "tests/integration/typed_modules"
  let input ← Compiler.Coverage.loadFile (dir / "selected.vive") (some (dir / "refuse.vive"))
  let .standalone (some src) := input.evidence | throw (IO.userError "missing mixed file capture")
  let p := input.program
  let (result,_) ← IO.ofExcept (runHostObserved p "present" [.word 4])
  unless result.word == some 4 do throw (IO.userError "ignored selected UTF-8 provider")
  let texts := src.texts.map fun (path,text) =>
    (path, if path.endsWith "/refuse.vive" then text.replace "valid = 0" "valid = 1" else text)
  let raw : Source.Files := {texts,lexicalTexts := src.lexicalTexts,dependencies := src.dependencies}
  let changed ← IO.ofExcept (raw.restore src.surfaceCaptures.toArray)
  discard <| IO.ofExcept (Compiler.fromFiles changed)
  for name in ["valid","present"] do
    let (graph,named) ← IO.ofExcept (p.prepareRoots name)
    let sel ← IO.ofExcept (Selection.validate (Selection.standalone p) p graph named name)
    discard <| IO.ofExcept (Whole.certify (src.catalog p) sel)
    if (Whole.certify (fileCatalog changed p) sel).isOk then
      throw (IO.userError s!"{name}: accepted a changed provider body")

private def aliases := "module copies;
pub domain N = 0..255;
make(x:N) -> Result[N,N] { return Ok(x); }
clear(x:N,y:N) -> N { x = 0; y = 0; return x + y; }
pub copies(n:N) -> Result[N,N] {
  r := make(n);
  x := r?;
  y := r?;
  r = Err(7);
  if x == y { return Ok(x + clear(x,y)); }
  return Err(6);
}
pub fn allocate(val x:word, val y:word) -> data:owner {
  owner.from(data,x,y)?;
}"

private def window := "module window;
pub domain Word = 0..18446744073709551615;
first(view b:Bytes)->Word { return Word(b[0]); }
pub subview(view b:Bytes,i:Word,j:Word)->Word { return first(b[i..j]); }
get(view words:Words)->Word { return Word(words[0]); }
pub cut(view words:Words,i:Word,j:Word)->Word { return get(words[i..j]); }"

private def slice := "private record Vec data:buffer<u8>
places: word
fn part edit vec:ref<Vec> val first count -> bytes:slice<u8>@vec
  data = &vec.data
  slice.open bytes data first count ?
fn octet edit vec:ref<Vec> val first count index -> result
  let view:slice<u8>
  data = &vec.data
  slice.open view data first count ?
  slice.read result view index u8 ?
fn fresh val size other -> cells:owner
  owner.new cells size ?
"

private def edits (text : String) (changes : List (String × String × String)) : IO Unit := do
  let (files,p) ← unit text
  for (entry,before,after) in changes do
    let (g,named) ← IO.ofExcept (p.prepareRoots entry)
    let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g named entry)
    discard <| IO.ofExcept (Whole.certify (fileCatalog files p) v)
    let (wrong,_) ← unit (text.replace before after)
    if (Whole.certify (fileCatalog wrong p) v).isOk then
      throw (IO.userError s!"{entry}: accepted '{after}' instead of '{before}'")

private def scalars := "places: word
fn pair val x y:f64 -> left right
  let a b:f64
  a, b = x, y
  left, right = a.bits, b.bits
fn agree val n -> result
  a = 0
  b = 0
  c = 0
  while a < n
    a +%= 1
    c = a
  result = a +% c
host Row before:word after:word
fn lookup val items:slice.Row val index -> result
  guard index < items.len
  row = items[index]
  return row.before
"

/-- A specialized view may change its shape, but must use the geometry
    of the instantiated type. Leave all names and types intact. -/
private def misplace : Instr → Instr
  | .step (.object (.view v s x n opening)) y z =>
    let layout := {opening.layout with offsets := opening.layout.offsets.reverse}
    .step (.object (.view v s x n {opening with layout})) y z
  | ins => ins

private def specialized : IO Unit := do
  for (path,entry) in [("place_values/values","projected_discard"),("objects/generic","probe"),
      ("objects/packets","packet_page"),("object_views/access","replace")] do
    let file := System.FilePath.mk ("tests/integration/" ++ path ++ ".vive")
    let files ← Source.load file
    let p ← IO.ofExcept (Compiler.fromFiles files)
    let (g,named) ← IO.ofExcept (p.prepareRoots entry)
    let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g named entry)
    let whole ← IO.ofExcept (Whole.certify (fileCatalog files p) v)
    if entry == "packet_page" then
      discard <| IO.ofExcept (Framed.certify whole)
      let changed := files.texts.map fun (name,src) => (name,src.replace "sizeof<Page<T>>" "alignof<Page<T>>")
      let edited ← Source.load file changed
      if (Whole.certify (fileCatalog edited p) v).isOk then
        throw (IO.userError "accepted alignment instead of size")
    if entry == "replace" then
      let procs := g.procs.map fun q =>
        Selection.physical q.decl (q.code.map misplace) q.cleanup q.occupancy
      if (Selection.validate (Selection.standalone p) p {g with procs} named entry).isOk then
        throw (IO.userError "accepted reversed field offsets")

private def providerJoin := "module arms;
extern c threadsafe noescape zero(edit dst:mutbytes) = ff_zero;
pub fn joined(edit left:mutbytes,edit right:mutbytes) {
  if try invoke parallel zero(left) | zero(right) {} else { fail; }
}"

/-- Toggling total dispatch changes which workers start when admission
    refuses a conditional launch. The serial instruction graph is intact. -/
private def partitions : IO Unit := do
  let source := "module cuts;
domain Index = 0..127;
domain Failure = 0..0;
worker(edit part:Bytes,value:Index)->Index { return Index(part.len)+value; }
pub run(edit data:Bytes,a:Index,b:Index)->Result[Index,Failure] !{spawn} {
  extent := Index(data.len);
  scope jobs {
    x := (spawn jobs { return worker(data[0..a],1); })?;
    y := (spawn jobs { return worker(data[a..b],2); })?;
    z := worker(data[b..extent],a);
    return Ok((await x)+(await y)+z);
  }
}"
  let (files,p) ← unit source
  let (g,named) ← IO.ofExcept (p.prepareRoots "run")
  let .ok (some (.value c)) := fileCatalog files p "run" | throw (IO.userError "missing scope")
  let check := fun graph => Tasks.Prefix.certify (c.concrete named) graph "run"
  let initial ← IO.ofExcept (check g)
  let result ← IO.ofExcept (Tasks.Observe.certify initial)
  let parent := initial.body.proc
  let errorPC := result.observe.branch.failure
  let some (.step (.set dst _) yes no) := (parent.code[errorPC]? : Option Instr)
    | throw (IO.userError "expected result publication")
  let broken := parent.withCode (parent.code.set! errorPC (.step (.set dst (.lit 7)) yes no))
  let graph := {g with procs := g.procs.map fun q => if q.decl.name == parent.decl.name then broken else q}
  let launched ← IO.ofExcept (check graph)
  if (Tasks.Observe.certify launched).isOk then throw (IO.userError "accepted wrong launch error constructor")
  let swapped := ((source.replace "0..a" "0..b").replace "a..b" "b..a").replace "b..extent" "a..extent"
  for edit in [swapped,source.replace "a..b],2" "a..b],1",source.replace "b..extent],a" "b..extent],b"] do
    let (changed,_) ← unit edit
    let .ok (some (.value other)) := fileCatalog changed p "run" | throw (IO.userError "missing edited scope")
    if (Tasks.Prefix.certify (other.concrete named) g "run").isOk then
      throw (IO.userError "accepted different launch windows or captured values")

private def snapshots : IO Unit := do
  let source := "module snap;
domain Index = 0..127;
domain Failure = 0..0;
worker(view a:Bytes,n:Index)->Index { return Index(a[n]); }
pub run(view a:Bytes,view b:Bytes,n:Index)->Result[Index,Failure] !{spawn} {
  scope jobs {
    x := (spawn jobs { return worker(b,n); })?;
    y := (spawn jobs { return worker(b,1); })?;
    z := worker(b,n);
    return Ok((await x)+(await y)+z);
  }
}"
  let (files,p) ← unit source
  let (g,named) ← IO.ofExcept (p.prepareRoots "run")
  let check := fun files => match fileCatalog files p "run" with
    | .ok (some (.value c)) => (Tasks.Ordinary.certify (c.concrete named) g "run").map (fun _ => ())
    | _ => .error "missing task scope"
  IO.ofExcept (check files)
  for edit in [source.replace "worker(b," "worker(a,",source.replace "worker(b,1)" "worker(b,2)"] do
    let (changed,_) ← unit edit
    if (check changed).isOk then throw (IO.userError "accepted changed task captures")

private def scheduling : IO Unit := do
  let (files,p) ← unit providerJoin
  let root := "joined"
  let (g,named) ← IO.ofExcept (p.prepareRoots root)
  let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g named root)
  let cert ← IO.ofExcept (Whole.certify (fileCatalog files p) v)
  discard <| IO.ofExcept (Scheduling.certify cert.meaning g root)
  let q ← IO.ofExcept (g.procedure root)
  let [pc] := Parallel.gates q | throw (IO.userError "expected one worker split")
  let line := q.decl.body[pc]!
  let altered := {q with decl := {q.decl with body := q.decl.body.set! pc {line with totalFork := !line.totalFork}}}
  let changed := {g with procs := g.procs.map fun x => if x.decl.name == root then altered else x}
  discard <| IO.ofExcept (Alignment.certify cert.meaning changed root)
  if (Scheduling.certify cert.meaning changed root).isOk then
    throw (IO.userError "accepted a changed worker launch policy")

  -- A finite jump to the relocated entry preserves the worker actions.
  -- A cycle in front of that entry prevents the worker from running.
  let gate ← IO.ofExcept (Parallel.site q pc)
  let q ← IO.ofExcept (g.procedure gate.left.name)
  let moved := fun dst =>
    let decl := {q.decl with body := q.decl.body.push q.decl.body[0]!}
    let code := (q.code.set! 0 (.jump dst)).push q.code[0]!
    let after := CheckedProc.ofCode decl code (calls := SSA.signatures (g.procs.map (·.decl)))
    {g with procs := g.procs.map fun x => if x.decl.name == q.decl.name then after else x}
  let delayed := moved q.code.size
  discard <| IO.ofExcept (Scheduling.certify cert.meaning delayed root .actions)
  if (Scheduling.certify cert.meaning delayed root).isOk then throw (IO.userError "missed an inserted tick")
  if (Scheduling.certify cert.meaning (moved 0) root .actions).isOk then
    throw (IO.userError "accepted a worker spinning before a foreign call")

/-- The two frames agree on either exit, so reversing the adapter's
    branches would pass an occupancy check and change the caller's status. -/
private def forwarding : IO Unit := do
  edits providerJoin [("joined","ff_zero","ff_other")]
  let (files,p) ← unit providerJoin
  let leaf ← IO.ofExcept (p.procedure "zero")
  let arm ← IO.ofExcept (Frame.providerArm p leaf.decl.origin leaf)
  let q ← IO.ofExcept (p.procedure arm.val)
  let code := q.code.set! 1 (.ret false) |>.set! 2 (.ret true)
  let bad := {q with graph := SSA.build q.decl code (SSA.signatures (p.procs.map (·.decl)))}
  let changed := {p with procs := p.procs.map fun f => if f.decl.name == arm.val then bad else f}
  let (g,n) ← IO.ofExcept (changed.prepareRoots "joined")
  let v ← IO.ofExcept (Selection.validate (Selection.standalone changed) changed g n "joined")
  if (Whole.certify (fileCatalog files changed) v).isOk then
    throw (IO.userError "accepted reversed provider exits")

private def packageValue := "module value;
pub domain A = 0..15;
pub domain B = 0..15;
choose[T](x:T,y:T)->T { if x<y { return x; } return y; }
pub a(x:A,y:A)->A { return choose(x,y); }
pub b(x:B,y:B)->B { return choose(x,y); }"

private def packages : IO Unit := do
  let dir ← IO.currentDir
  let module : Surface.Package.ModuleSpec := {name := "value",surface := some ["source.vive"]}
  let request : Compiler.Package.SourceRequest := {
    identity := "value@1",directory := dir.toString,sources := [],logicalModules := some [module]}
  let files := Std.HashMap.ofList [((dir / "source.vive").toString,packageValue)]
  let a ← Compiler.Package.admitSources request [] [] (some files)
  let units := [a.product.image]
  let p ← IO.ofExcept (Compiler.Package.link units)
  for q in p.procs do
    let entry := q.decl.name
    let (g,named) ← IO.ofExcept (p.prepareRoots entry)
    let v ← IO.ofExcept (Selection.validate (Selection.packages units) p g named entry)
    let cert ← IO.ofExcept (Whole.certify (packageCatalog [a] p units) v)
    unless cert.members.all (·.authored.isSome) do throw (IO.userError "lost a closed source instance")

/-- Direct transfer leaves the generated vector finalizer unreachable.
    Give the skipped block a failure edge without adding the missing worker. -/
private def skippedCleanup : IO Unit := do
  let input ← Compiler.Coverage.loadFile "../surface/tests/records/owned-wrappers/factories/source.vive"
    (some "std/owned_vector.vive")
  let entry := "forward"
  let (g,names) ← IO.ofExcept (input.program.prepareRoots entry)
  let source := Selection.standalone input.program
  let v ← IO.ofExcept (Selection.validate source input.program g names entry)
  let .client catalog := input.evidence | throw (IO.userError "missing client syntax")
  discard <| IO.ofExcept (Whole.certify catalog v)
  let some raw := source.read entry | throw (IO.userError "missing forwarding body")
  let some (.jump next) := (raw.code[0]? : Option Instr) | throw (IO.userError "missing cleanup block")
  let changed := {raw with code := raw.code.set! 0 (.step .choice next 1)}
  let context := {v.context with source := {source with
    definition := fun n => if n == entry then some changed else source.definition n}}
  if (context.worker entry).isOk then throw (IO.userError "lost a reachable finalizer")

/-- Compare the selected worker with a changed *authored* exit or guard.
    The fixture still resolves to a framed command program in either case. -/
private def framedEdits (catalog : Catalog) (p : Checked)
    (changes : List (String × String × String)) : IO Unit := do
  for (name, before, after) in changes do
    let (g, names) ← IO.ofExcept (p.prepareRoots name)
    let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g names name)
    discard <| IO.ofExcept (Framed.certify (← IO.ofExcept (Whole.certify catalog v)))
    let q ← IO.ofExcept (g.procedure name)
    let .ok (some (.framed s)) := catalog name | throw (IO.userError s!"missing {name}")
    let tokens := s.body.tokens.map fun t => if t.text == before then {t with text := after} else t
    let wrong := {s with body := {s.body with tokens}}
    let commands ← IO.ofExcept (Framed.script wrong p name q.decl.origin)
    if (Frame.certifyCommands v.context g q (.ok commands)).isOk then
      throw (IO.userError s!"{name}: accepted stale code after changing {before} to {after}")

private def ownedArrayEdit : IO Unit := do
  let (arrays,p) ← unit "fn touch(edit x:owner, mode:word)
  guard !mode
fn edit_row(edit rows:owner[3], i mode:word)
  touch(edit rows[i], mode)?"
  let (g,ids) ← IO.ofExcept (p.prepareRoots "edit_row")
  let some q := g.procs.find? (fun p => p.code.any (· matches .step (.object (.openPrefix ..)) ..))
    | throw (IO.userError "missing fixed-array edit")
  let some req := ResidentEdit.request? (← IO.ofExcept (Whole.read (fileCatalog arrays p) ids q.decl.name))
    | throw (IO.userError "missing fixed-array request")
  let picked ← IO.ofExcept (ResidentEdit.bindWorker req p ids g q)
  let pc := picked.adapter.proof.call.no
  let .step (.exchange a _ item) yes no := q.code[pc]! | throw (IO.userError "missing restoration")
  let wrong := q.withCode (q.code.set! pc (.step (.exchange a (.lit 0) item) yes no))
  if (ResidentEdit.selected? g wrong).isSome then
    throw (IO.userError "accepted refusal restoring the wrong resident")

private def framedSyntax : IO Unit := do
  let choice ← IO.FS.readFile "tests/integration/source_forms/local_choice.vive"
  for source in [choice, choice.replace "=> if" "-> :word = if"] do
    let (file,p) ← unit source
    unless (← IO.ofExcept (runHostObserved p "main" [])).1.ok do throw (IO.userError "wrong local choice")
    let q ← IO.ofExcept (p.procedure "choose")
    let some (.step (.call pick ..) ..) := (q.code[0]? : Option Instr) | throw (IO.userError "missing local choice")
    framedEdits (fileCatalog file p) p [(pick,"==","!="),(pick,"3","5"),(pick,"-","-%")]
  let predicates ← IO.FS.readFile "tests/integration/source_forms/column_predicates.vive"
  let (file,p) ← unit predicates
  framedEdits (fileCatalog file p) p [("choose","9","2"),("empty","&&","||")]
  let methods ← IO.FS.readFile "tests/integration/source_forms/column_methods.vive"
  let (file,p) ← unit methods
  framedEdits (fileCatalog file p) p [("probe","left","right"),("probe","||","&&")]
  let ordered ← IO.FS.readFile "tests/integration/source_forms/ordered_value.vive"
  let (file,p) ← unit ordered
  framedEdits (fileCatalog file p) p [("choose","x","y"),("choose","22","23"),("choose","11","10")]
  let suffix ← IO.FS.readFile "tests/integration/source_forms/declared_results.vive"
  let typed := "kind:word width flags:word=0"
  for fields in [typed, "kind:word, width flags:word=0"] do
    let (file,p) ← unit (suffix.replace typed fields)
    framedEdits (fileCatalog file p) p [("decode","5","8"),("decode","6","9"),("pair","4","5"),("small","4","5")]
  for fields in ["kind width flags:word=0", "kind:word, width:word=0, flags:word=1"] do
    if (Source.parse (suffix.replace typed fields)).isOk then throw (IO.userError s!"accepted ambiguous result defaults '{fields}'")
  let (file,program) ← unit "module scale; pub fn once() -> value:f32 = static((16777216.0 + 1e0) - 16777216.0);"
  framedEdits (fileCatalog file program) program [("once","1e0","2e0")]
  for extra in ["out = 1","/*"] do
    let source := "fn probe() -> out:word = 0\n  " ++ extra
    if (Source.parse source).isOk then throw (IO.userError s!"discarded '{extra}' after an inline body")
  let family := "codes Kind
  Red
end
fn copy x:word -> y:word = x
fn probe() -> out:word
  static for k in Kind
    invoke copy 7 out ?
  return out"
  for header in ["k, in Kind","k in [Kind::+]"] do
    if (Source.parse (family.replace "k in Kind" header)).isOk then
      throw (IO.userError s!"accepted invalid static family header 'for {header}'")
  let table := (family.replace "k in Kind" "k in [\n    7,\n  ]").replace "invoke copy 7" "invoke copy k"
  let call := (family.replace "k in Kind" "(op,val_) in [(copy,7)]").replace "invoke copy 7" "invoke {op} {val_}"
  let columns := ((family.replace "  Red" "  columns value:u8\n  Red 7").replace "k in Kind" "(k,value) in Kind").replace
    "invoke copy 7" "invoke copy value"
  let filtered := "codes Action = Skip Keep=7 Save=12
codes Row columns action:u8<Action>=Skip
  A
  B action: Keep
fn probe() -> out:word
  static for row in Row
    static if Row::{row}.action in Action::[Keep Save]
      static let value = (if Row::{row}.action in 4..=8 then Action::Keep else 1 / 0)
      static spelling := nameof(Action, value)
      out = Action::{spelling}
  return out"
  let mixedRows := (filtered.replace "action:u8<Action>=Skip" "action:u8<Action>=Skip cost:u8 scale:u8=1").replace
    "  A\n  B action: Keep" "  A 4\n  B Keep 7 scale: 2\n  C action: Skip 2"
  if (Source.parse (filtered.replace "nameof(Action, value)" "nameof(Action, 6)")).isOk then
    throw (IO.userError "accepted an unassigned code")
  let named := "fragment\tSet(v)
  out = v
family\tF(n,v)
  fn n() -> out:word
    expand\tSet(v)
instantiate\tF(probe,7)"
  let bound := "arithmetic wrapping
static table Bytes
  i32 3
fn probe() -> out:word
  static for T k in Bytes
    static let small = k < T.bit_width / 8
    static if !small
      missing()
    static k := if small then 2 * k + 1 else 1 / 0
    static if small
      static let k = 0 -% 1
      out = k
    static if k & 6 && T.min.bits > T.bit_mask
      out = k
  return out"
  for bad in [bound.replace "1 / 0" "3 +",bound.replace "0 -% 1" "0 - 1",
      bound.replace "T.bit_width" "i64.min"] do
    if (Source.parse bad).isOk then throw (IO.userError "accepted invalid static initializer")
  let declarationLoop := "family Rows(items)
  static for name value in items
    static {answer} := value
    fn name() -> out:word = {answer}
instantiate Rows([(probe, 7)])"
  let selected := "static\tfor(n,v) in [ /* rows
] inside comment
  */
  (probe,7)
]
# selected row
  fn n() -> out:word
    /* ignored
import missing.vive
    */
// value from the table
    out = v"
  let scopedCodes := "codes: Choice, Other
codes Choice
  Ready=7
end
codes Other
  Ready=1 Waiting=2
end
private fn waiting() -> n:word = ::Waiting
fn probe(Ready:word) -> out:word
  codes: Choice
  guard waiting()? == Other::Waiting
  select.eq out Ready ::Ready Other::Ready ::Ready"
  let (flags,p) ← unit "codes Signal
  Ready=1 Error=63
end
record Request level:word derive copy forget
fn probe(row:Request) -> mask:word
  place Ready = row.level, Signal = row.level
  return maskof(Signal, Ready, Error: Ready)"
  framedEdits (fileCatalog flags p) p [("probe","Error","Ready")]
  let nestedProducer := "type Cells<T> = buffer<T>
private fn empty<T>() -> data:Cells<T>
  buffer.init data 0 ?
private fn through<T>(take item:T) -> item
  return
private fn count<T>(take extra:Cells<T>, edit first:Cells<T>, take bias:word) -> n:word
  n = first.len +% extra.len +% bias
  drop(extra)
fn probe() -> out:word
  using a:Cells<u8> = through(empty()?)?
  low, high := 2, 7
  return count(empty()?, edit a, max(low, high))?"
  for source in [family,table,call,columns,filtered,mixedRows,named,bound,declarationLoop,selected,scopedCodes,nestedProducer] do
    let (members,program) ← unit source
    framedEdits (fileCatalog members program) program [("probe","7","8")]
  let (scope,workers) ← unit "namespace\tns # local calls
arithmetic\twrapping # increment modulo the word width
fn\tincrement(val x:word) -> y:word
  y = x + 1
fn decrement(val x:word) -> y:word
  y = x - 1
fn probe(val x:word) -> y:word
  y = increment(x)
  y = y + 1"
  framedEdits (fileCatalog scope workers) workers
    [("ns_probe","1","2"),("ns_probe","increment","decrement")]
  let files ← Source.load "tests/integration/source_forms/frame_places.vive"
  let p ← IO.ofExcept (Compiler.fromFiles files)
  framedEdits (fileCatalog files p) p
    [("tagged", "-%", "+%"), ("split", "7", "8"), ("increment", "!=", "==")]
  let (borrowed,holders) ← unit "places: word
record Pair x:word z:word
record Box left:Pair y:word
fn bump edit y -> old
  old = y
  y +%= 1
fn inspect(input:ref<word>, ignored:word) -> out
  ref.word(out,input)
fn coupled edit b:Box -> out
  return inspect(&b.left.x,bump(edit b.y)?)?
fn first val x y -> out = x
fn projected edit b:Box -> out
  return first(b.left.x,bump(edit b.left.x)?)?
fn together(wide:ref<Box>, part:ref<word>) -> out
  ref.word(out,part)
  return out +% wide.left.x
fn share edit b:Box -> out
  old = bump(edit b.left.x)?
  return together(&b,&b.left.x)?"
  framedEdits (fileCatalog borrowed holders) holders [("coupled","x","z"),("projected","x","z"),("share","x","z")]
  -- A missing final reassembly can leave the ordinary action
  -- schedule intact while losing the edited field in the output.
  let (g,names) ← IO.ofExcept (holders.prepareRoots "coupled")
  let v ← IO.ofExcept (Selection.validate (Selection.standalone holders) holders g names "coupled")
  let q ← IO.ofExcept (g.procedure "coupled")
  let .ok (some (.framed s)) := fileCatalog borrowed holders "coupled" | throw (IO.userError "missing coupled")
  let code : Array Instr := q.code.map fun ins => match ins with
    | .step (.pack ..) y _ => .jump y
    | _ => ins
  let skipped := {q with graph := SSA.build q.decl code (SSA.signatures (g.procs.map (·.decl)))}
  discard <| IO.ofExcept (Frame.certifyCommands v.context g skipped (Framed.script s holders "coupled" q.decl.origin))
  if (Framed.Body.certify s v.context g skipped).isOk then throw (IO.userError "lost the restored field in the returned box")
  let (loops,q) ← unit "places: word
fn count val first last -> n
  n = 0
  for i in first..last
    if i == 9
      break
    n +%= i
fn swap bytes:mutbytes, big i j -> result
  x = bytes.u16(big)[i]?
  bytes.u16(big)[j] = x
  return x
fn includes val x -> result
  guard x in 0..255
  y = x in \"abcd\" || x in [3, 4]
  return if y then 1 else 0
fn literal dst:mutbytes, pos -> result
  return dst.write(pos, \"abcdefghijk\")?"
  framedEdits (fileCatalog loops q) q
    [("count", "break", "continue"), ("count", "last", "first"), ("swap", "big", "j"),
      ("includes", "255", "254"), ("includes", "||", "&&"),
      ("literal", "\"abcdefghijk\"", "\"abcdefghijl\"")]
  let (views,host) ← unit scalars
  framedEdits (fileCatalog views host) host [("lookup", "before", "after")]
  let cells ← Source.load "tests/integration/objects/packets.vive"
  let storage ← IO.ofExcept (Compiler.fromFiles cells)
  framedEdits (fileCatalog cells storage) storage [("sample", "index", "0")]

  let sync ← Source.load "std/tests/sync/results.vive"
  let workers ← IO.ofExcept (Compiler.fromFiles sync)
  framedEdits (fileCatalog sync workers) workers [("outcomes", "*%", "+%"), ("read_pair", "first", "second")]
  for (file, edits_) in [("closure", [("sum", "+%", "-%"), ("_closure_3_sum_0", "+%", "-%")]),
                          ("implement", [("_closure_4_mask_0", "^", "|")])] do
    let input ← Source.load (System.FilePath.mk ("tests/integration/callable/" ++ file ++ ".vive"))
    let app ← IO.ofExcept (Compiler.fromFiles input)
    framedEdits (fileCatalog input app) app edits_
  let (nested, ranges) ← unit "module ranges;

pub fn run(n:word) -> result:word {
  let add = fn(x:word) -> value:word {
    let total:word = 0;
    for i in 1..x { total = total +% i; }
    return total;
  };
  let total:word = 0;
  for j in 2..n {
    total = total +% add(j)?;
  }
  return total;
}"
  framedEdits (fileCatalog nested ranges) ranges [("run", "2", "3"), ("_closure_3_run_0", "1", "2")]
  let input ← Source.load "tests/integration/object_views/access.vive"
  let views ← IO.ofExcept (Compiler.fromFiles input)
  framedEdits (fileCatalog input views) views
    [("readings_total", "u24be", "u24le"), ("mark_readings", "0", "1"), ("copy_float", "0", "1"),
     ("mark_regions", "offset", "n"), ("update_batch", "1", "0"), ("nested_edit", "inner", "0"),
     ("accumulate", "inner", "0"), ("accumulate", "+", "+%")]
  let (products, p) ← unit "record Grid repr C
  lo hi:word
  derive copy forget
fn bump(edit rows:mutview<Grid>)
  rows[0].hi += 1
fn update_row(edit rows:mutview<Grid>, i:word) -> hi:word
  bump(edit rows[i,1])?
  return rows[i].hi
fn update_first(edit rows:mutview<Grid>, i n:word) -> hi:word
  invoke update_row(edit rows[i,n],0,hi)?
fn update(edit cell:Grid)
  cell.lo += 1
fn choose(edit rows:array<array<Grid,2>,2>, i j:word)
  update(edit rows[i][j])?"
  framedEdits (fileCatalog products p) p [("bump", "hi", "lo"),
    ("update_row", "1", "2"), ("update_first", "n", "i"), ("choose", "j", "i")]
  let (rows,r) ← unit "type Rows = array<array<array<word,2>,2>,2>
struct Row values:array<word,2>
fn assign(edit rows[i](values):slots<Row>, i j item:word)
  values[j] = item
fn assign_cell(edit row:cell<cell<Row>>, i j item:word)
  row[i][i].values[j] = item
fn get(xs:view<word>, n:u8) -> x:word = xs[word(n)]
fn bump(edit rows:Rows, i:word, j:u8) -> k:u8
  rows[i][word(j)][word(j)] +%= 1
  return j
fn inspect(edit rows:Rows, i:word, j:u8) -> old middle fresh:word
  prior := get(rows[i][word(j)], bump(edit rows,i,j)?)?
  current := rows[i][word(bump(edit rows,i,j)?)][word(j)]
  return prior, current, rows[i][word(u32(j))][word(j)]"
  framedEdits (fileCatalog rows r) r [("assign","j","i"),("assign_cell","j","i"),("bump","1","2"),("inspect","i","0")]
  let (editor, r) ← unit "module resident;
record Cell { stamp:word; }
pub fn put(edit groups:buffer<Cell>, index:word) -> out:word {
  let bump = fn(x:word) -> new:word { return x +% 1; };
  groups[index].stamp = bump(17)?;
  return groups[index].stamp;
}"
  framedEdits (fileCatalog editor r) r [("put", "17", "18")]
  let input ← Source.load "tests/integration/objects/storage.vive"
  let buffers ← IO.ofExcept (Compiler.fromFiles input)
  let catalog := fileCatalog input buffers
  framedEdits catalog buffers [("mark_sheet", "3", "4"), ("set_item", "17", "18"), ("edit_buffer", "9", "8"), ("write_at", "index", "value")]
  -- The outer cell must recover the edited slot table even when its handler refuses.
  let (graph,names) ← IO.ofExcept (buffers.prepareRoots "edit_child")
  let some box := graph.procs.find? (fun p => p.decl.args.head?.any (fun a => a.ty matches .cell _))
    | throw (IO.userError "missing outer cell")
  let some source := ResidentEdit.request? (← IO.ofExcept (Whole.read catalog names box.decl.name))
    | throw (IO.userError "missing source cell edit")
  let edit ← IO.ofExcept (ResidentEdit.bindWorker source buffers names graph box)
  let broken := box.withCode (box.code.set! edit.adapter.proof.call.no (.ret false))
  if (ResidentEdit.selected? graph broken).isSome then
    throw (IO.userError "accepted refusal without restoring the resident")
  for q in buffers.procs do
    if q.decl.name.startsWith "_exchange_" then
      let .framed body ← IO.ofExcept (catalog.retained q.decl.name) | throw (IO.userError q.decl.name)
      discard <| IO.ofExcept (Framed.script body buffers q.decl.name q.decl.origin)
  let input ← Source.load "tests/integration/integers/kernels.vive"
  let integers ← IO.ofExcept (Compiler.fromFiles input)
  framedEdits (fileCatalog input integers) integers [("combine", "+", "+%"), ("combine_scores", "+", "-")]
  let input ← Source.load "tests/integration/ambient_f32/policy.vive"
  let floats ← IO.ofExcept (Compiler.fromFiles input)
  framedEdits (fileCatalog input floats) floats [("policy", "+", "/")]
  let entries ← Source.load "tests/integration/native_assembly/segments.vive"
  let segments ← IO.ofExcept (Compiler.fromFiles entries)
  framedEdits (fileCatalog entries segments) segments [("read_word", "u32le", "u32be")]

  let rows ← Source.load "tests/integration/source_forms/table_rows/caller.vive"
  let tables ← IO.ofExcept (Compiler.fromFiles rows)
  framedEdits (fileCatalog rows tables) tables [("caller", "letters", "values")]

  let (owners,r) ← unit "private record Cell value:word
private variant Status = Before n:word data:buffer<u8> | After n:word data:buffer<u8>
private record Message body:Status
places: word
fn revise(edit message:Message)
  with edit message.body as Before(..)?
    guard n != 7
    n = 8
fn phase(message:ref<Message>) -> phase:word
  match &message.body
    Before(_,_) => return 1
    After(_,_) => return 2
fn change edit left right:Cell val amount
  with edit left as a
    on fail
      a = 8
      fail
    with edit right as b
      guard amount != 0
      a = b
      b = amount
fn settle(take first:owner, edit cell:Cell, take second:owner)
  using first
  with edit cell as value
    using second
      value = 8
fn make(val n) -> cell:Cell
  guard n != 0
  return Cell(n)
fn transfer(val n) -> cell:Cell
  using on fail saved := make(n)?
    guard saved.value != 2
    return move saved
fn offer(take a b:Cell) ! b
  drop a
  guard b.value == 1
  drop b
fn pair(val n)
  offer(make(1)?, make(n)?)?"
  framedEdits (fileCatalog owners r) r
    [("revise", "Before", "After"), ("phase", "1", "2"),
     ("change", "edit", "move"), ("change", "8", "9"), ("settle", "using", "drop"),
     ("transfer", "2", "3"), ("pair", "1", "2")]
  let settle ← IO.ofExcept (r.procedure "settle")
  let actions := settle.code.toList.filterMap fun
    | .step (.drop i) .. => some ("drop", settle.decl.slots[i]!.name)
    | .step (.pack i _) .. => some ("pack", settle.decl.slots[i]!.name)
    | _ => none
  unless actions == [("drop","second"),("pack","cell"),("drop","first")] do
    throw (IO.userError "scoped drops and record restoration ran out of order")

  let (match_, cases) ← unit "private variant Choice = Full item:word | Empty
places: word
fn choose val x -> result:Choice
  return Full(x)
fn unpacked take item:Choice -> result
  match item
    Full(x) => x
    Empty => 0
fn category val x -> result
  match x
    70 => 1
    71 | 72 => 2
    73 => 3
    75 => 4
    78 => 5
    81 => 6
    _ => 7
fn kind data:bytes -> result
  match data
    \"XY\" => 1
    \"Z\" => 2
    _ => 3"
  framedEdits (fileCatalog match_ cases) cases [
    ("choose", "x", "1"), ("unpacked", "0", "1"), ("category", "73", "74"), ("kind", "1", "0")]

/-- The old value of pos must survive the nested call in both exits.
    Reject the proposed shortcut that reads pos again at publication. -/
private def returnOrder : IO Unit := do
  let (files,p) ← unit "places: word
fn tick edit pos -> old
  old = pos
  pos +%= 1
fn scalar val n -> out
  stage(results)
  return n
fn staged val n -> pos old last
  stage(results)
  pos = n
  return pos, tick(edit pos)?, pos +% 5
fn refusal val n -> pos old ! pos old
  pos = n
  if n == 0
    fail pos, tick(edit pos)?
  return tick(edit pos)?, pos"
  for n in ["scalar", "staged", "refusal"] do
    let (g, names) ← IO.ofExcept (p.prepareRoots n)
    let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g names n)
    let .ok (some (.framed s)) := fileCatalog files p n | throw (IO.userError s!"missing {n}")
    let q ← IO.ofExcept (g.procedure n)
    let ⟨b,_⟩ ← IO.ofExcept (Framed.Body.certify s v.context g q)
    let plan ← IO.ofExcept (Framed.readProgram s q.decl.origin)
    let some row := plan.exits.toList.findSome? (·.tuple?) | throw (IO.userError "missing return tuple")
    let some x := row.result.values.head? | throw (IO.userError "missing first operand")
    let last ← IO.ofExcept (row.result.returnPC b.script)
    let lost := {x with saved := x.place}
    if (Framed.Capture.certify (.prepare (Frame.Expansion.source b) q) row.spec.1 last lost).isOk then
      throw (IO.userError s!"{n}: accepted an operand without its declared staging copy")

/-- Moving a lexical read marker after an editing operand changes
    the value the callee receives. The checked slot trace rejects it. -/
private def beforeIssue (xs : Framed.CallOutputs) : Framed.CallOutputs :=
  ⟨xs.actions,xs.first,xs.first⟩

private def inputOrder : IO Unit := do
  let (files,p) ← unit "places: word
type Tick = word
fn bump edit pos -> old ! old
  old = pos
  guard pos < 16
  pos +%= 1
fn plus left right -> out
  return left +% right
fn caller val n:Tick -> out
  guard n in 0..32
  if n == 0 || n == bump(edit n)?
    return n
  return plus(n,bump(edit n)?)?"
  let (g, names) ← IO.ofExcept (p.prepareRoots "caller")
  let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g names "caller")
  let .ok (some (.framed s)) := fileCatalog files p "caller" | throw (IO.userError "missing caller")
  let q ← IO.ofExcept (g.procedure "caller")
  let ⟨b,_⟩ ← IO.ofExcept (Framed.Body.certify s v.context g q)
  let plan ← IO.ofExcept (Framed.readProgram s q.decl.origin)
  let some interval := plan.members[0]? | throw (IO.userError "missing membership test")
  let .call op args := interval.token | throw (IO.userError "missing interval")
  let changed := {interval with token := .call op (args.set! 2 (.literal (op.toSite.token "33") 33))}
  if (changed.certify (Frame.Expansion.source b) q).isOk then
    throw (IO.userError "accepted a different upper bound")
  let some guard_ := plan.conditions[0]? | throw (IO.userError "missing condition")
  let .binary t left right := guard_.term | throw (IO.userError "missing disjunction")
  let wrong := Framed.Condition.Site.mk (.binary {t with text := "&&"} left right) guard_.atoms guard_.yes guard_.no
  if (wrong.check (Frame.Expansion.source b)).isOk then
    throw (IO.userError "accepted the wrong branch for the editing operand")
  let .binary eq lhs rhs := right | throw (IO.userError "missing comparison")
  let other := Framed.Condition.Site.mk (.binary t left (.binary eq (.literal (lhs.site.token "0") 0) rhs)) guard_.atoms guard_.yes guard_.no
  if (other.check (Frame.Expansion.source b)).isOk then
    throw (IO.userError "accepted a different lexical value before the edit")
  let some site := plan.calls.find? (·.target.text == "plus") | throw (IO.userError "missing plus")
  let inv ← IO.ofExcept (site.call b.script)
  let some x := site.arguments.inputs.head? | throw (IO.userError "missing first argument")
  let some r := x.read? | throw (IO.userError "missing first read")
  let late := {x with read? := some {r with first := site.first}}
  if (Framed.Invocation.all (Frame.Expansion.source b) q inv site.signature [late]).isOk then
    throw (IO.userError "accepted a lexical read after the second operand's edit")
  let early := {site with success := beforeIssue site.success}
  if (Framed.CallOutputs.check early (Frame.Expansion.source b) q inv).isOk then
    throw (IO.userError "accepted a reply before its value reached the caller's result")
  let some inner := plan.calls.find? (·.target.text == "bump") | throw (IO.userError "missing bump")
  let inv ← IO.ofExcept (inner.call b.script)
  let some refused := inner.failure? | throw (IO.userError "missing refusal")
  let early := {inner with failure? := some (beforeIssue refused)}
  if (Framed.CallOutputs.check early (Frame.Expansion.source b) q inv).isOk then
    throw (IO.userError "accepted a refusal before disposing of the unbound result")

private def callSyntax := "places: word

fn bump edit x -> previous
  previous = x
  x +%= 1

fn conditional_bump edit x -> result
  guard !(x == 0 || bump(edit x)? > 4), x else missed
  return 1
  missed:
  return 0

fn read_pair edit x -> low high ! low
  low = x
  guard x < 4
  high = bump(edit x)?

fn result edit x -> low high ! low
  low, high = read_pair(edit x)?

fn observed edit x -> out
  out = x +% bump(edit x)?

fn tail edit x -> result
  return bump(edit x)?

fn read_first(src:bytes) -> value = src[0]?
fn cut(src other:bytes, edit pos) -> value
  invoke read_first(src[pos,bump(edit pos)?],value)?

fn slices(a b:bytes) -> value = a[0]? +% b[0]?
fn cached(src other:bytes, edit pos) -> value
  invoke slices(src[0,pos],src[pos,bump(edit pos)?],value)?

fn bounded(src:bytes, edit pos) -> out
  total = 0
  for i, octet in src over pos..bump(edit pos)? +% 2
    if !octet break
    total +%= octet
  return total

fn write_next edit dst:mutbytes edit pos
  write dst[edit pos] u8(bump(edit pos)?) u16be(pos)

fn copy edit x y
  x = y
fn forward edit x y
  copy(.., edit y)?

fn add(edit out:word, n:word)
  out +%= n
fn widen(edit out:word, n:u8)
  add(..)?
fn pick<T> val first:word, left right:T -> :T = if first then left else right
fn step val back:word, stride:i64 -> :i64 = pick(back, -7, stride)?

record Counter total spare:word derive copy forget
fn advance(edit counter:Counter, prior:word)
  counter.total = prior +% 1
fn update(edit counter:Counter)
  advance(.., counter.total)?
fn gap edit counter other:&Counter edit label:bytes -> out = counter.total -% other.total +% label[2]?
fn distance edit counter spare:Counter -> out
  return gap(.., edit spare, edit \"v.1\")?

fn decimal val x:f32 -> value:f32
  value = x * (1.5 + -0.25)
fn times val x y:f64 -> result:f64
  result = x * y
fn plus val x y:i64 -> result:i64
  result = x +% y

fn echo val x -> result = x
fn local_result val x -> result
  if x
    echo x item ?
    result = item
  else
    echo 2 item ?
    result = item"

/-- The left operand must already be saved when the call edits x. The
    tuple-returning call separately publishes its first result on refusal. -/
private def framedCalls : IO Unit := do
  for binding in ["let cells:Batch =", "let cells:Store =", "let cells spare:Batch\n  cells =", "cells :="] do
    let (files,p) ← unit ("record Batch rows:buffer<word>
type Store = Batch
private fn make(n:word) -> store:Batch
  let rows:buffer<word>
  buffer.init rows n ?
  store = Batch(move rows)
fn run(n:word) -> count:word
  " ++ binding ++ " make(n)?
  count = cells.rows.len
  drop cells")
    let q ← IO.ofExcept (p.procedure "run")
    let some (.step (.call _ _ [_,dst] []) ..) := (q.code[0]? : Option Instr) | throw (IO.userError "missing call")
    unless q.decl.slots[dst]!.name == "cells" do throw (IO.userError "staged a vacant owner")
    framedEdits (fileCatalog files p) p [("run","n","0")]
  let (files,p) ← unit callSyntax
  let catalog := fileCatalog files p
  framedEdits catalog p [("cut", "src", "other"), ("cached", "src", "other"), ("write_next", "u16be", "u16le"), ("times", "*", "+"),
    ("bounded", "2", "3"), ("step", "7", "8"), ("conditional_bump", "||", "&&"),
    ("decimal", "1.5", "1.25"), ("plus", "+%", "-%"), ("update", "total", "spare"),
    ("distance", "spare", "counter"), ("distance", "\"v.1\"", "\"v.2\"")]
  for name in ["result","observed","tail","forward","widen","local_result"] do
    let (g,names) ← IO.ofExcept (p.prepareRoots name)
    let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g names name)
    discard <| IO.ofExcept (Framed.certify (← IO.ofExcept (Whole.certify catalog v)))
    if name == "observed" then
      let e := callSyntax.replace "x +% bump(edit x)?" "bump(edit x)? +% x"
      let (changed,_) ← unit e
      let .ok (some (.framed s)) := fileCatalog changed p name | throw (IO.userError "missing edited call")
      let q ← IO.ofExcept (g.procedure name)
      let commands ← IO.ofExcept (Framed.script s p name q.decl.origin)
      if (Frame.certifyCommands v.context g q (.ok commands)).isOk then
        throw (IO.userError "accepted reading the edited operand after the call")

private def recordABI : IO Unit := do
  let (files, graph) ← unit "module record_transport;
pub domain Count = -9..-2;
pub record Pair { value:Count; ready:Bool; }
pub sum Reply { Empty, Have(Pair) }
pub echo(value:Reply) -> Reply { return value; }"
  let .ok (some (.value body)) := fileCatalog files graph "echo" | throw (IO.userError "missing echo")
  let sig ← IO.ofExcept (Compiler.ValueABI.signature body.types body.fn)
  let q ← IO.ofExcept (graph.procedure "echo")
  discard <| IO.ofExcept ((Compiler.ValueABI.preflight sig q).mapError Compiler.ValueABI.Failure.explain)
  -- Omit each tag, active field and padding test in the compiled worker.
  -- The source contract stays fixed even when its physical width does.
  for (instr, pc) in q.code.zipIdx do
    if let .step (.cmp ..) yes _ := instr then
      let broken := q.withCode (q.code.set! pc (.jump yes))
      if (Compiler.ValueABI.preflight sig broken).isOk then
        throw (IO.userError s!"accepted missing input check at pc {pc}")

/-- The actual byte editor must be found under the authored store. The
    two same-typed fields also admit an exchange through independent locals,
    so typing alone cannot establish their order on either returned row. -/
private def octetEditor : IO Unit := do
  let (files,p) ← unit "type LE16 = bytes<u16le>
struct Pair data spare:u8[4]
struct Packet payload:Pair
private fn first(xs:view<u8>) -> :u8 = xs[0]
fn sample(src:&Packet, start count:word) -> :u8 = first(src.payload.data[start,count])?
fn edit_pair(edit pairs:Pair[2], offset:word)
  pairs[1].data.LE16[0] += 3
  pairs[1].data.LE16[offset] = 7
"
  framedEdits (fileCatalog files p) p [("sample","data","spare"),("sample","count","start")]
  let (g,names) ← IO.ofExcept (p.prepareRoots "edit_pair")
  let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g names "edit_pair")
  let whole ← IO.ofExcept (Whole.certify (fileCatalog files p) v)
  discard <| IO.ofExcept (Framed.certify whole)
  for m in whole.members do
    let q := m.actual
    let code := q.code
    let some (.step (.byteStore data off bits .u16le) yes no,i) :=
      code.zipIdx.find? (fun (ins,_) => ins matches .step (.byteStore ..) ..) | continue
    let some src := Framed.retained m.authored | throw (IO.userError "octet editor has no source")
    -- Use independent locals for the opened fields. The canonical named
    -- projections themselves prohibit repacking a sibling under the old name.
    let locals := q.decl.locals.map fun s => {s with placeHome := none}
    let selected := {q with decl := {q.decl with locals}}
    let check := fun (change : String) (code : Array Instr) (ok : Bool) => do
      let actual := selected.withCode code
      let graph := {g with procs := g.procs.map fun (p : CheckedProc) => if p.decl.name == q.decl.name then actual else p}
      discard <| IO.ofExcept ((Typing.certify graph "edit_pair").mapError (·.reason))
      if (Framed.Body.certify src v.context graph actual).isOk != ok then
        throw (IO.userError s!"wrong proof result for octet editor {change}")
    check "original" code true
    check "offset" (code.set! i (.step (.byteStore data bits bits .u16le) yes no)) false
    check "byte order" (code.set! i (.step (.byteStore data off bits .u16be) yes no)) false
    for exit in [false,true] do
      let edge := fun (ins : Instr) => match ins with
        | .step (.pack ..) next _ => match code[next]? with | some (.ret ok) => ok == exit | _ => false
        | _ => false
      let some (.step (.pack row [x,y]) a b,j) := code.zipIdx.find? (edge ·.1)
        | throw (IO.userError s!"missing returned row on exit {exit}")
      check s!"returned fields on exit {exit}" (code.set! j (.step (.pack row [y,x]) a b)) false
    return
  throw (IO.userError "missing octet editor")

/-- The pool passes a subrange. Both returning paths still owe the
    original buffer the contents of the full element loan. -/
private def poolRange : IO Unit := do
  let (files,p) ← unit (← IO.FS.readFile "std/tests/collections/orders.vive")
  let (g,names) ← IO.ofExcept (p.prepareRoots "check_pool")
  let v ← IO.ofExcept (Selection.validate (Selection.standalone p) p g names "check_pool")
  let catalog := fileCatalog files p
  discard <| IO.ofExcept (Framed.certify (← IO.ofExcept (Whole.certify catalog v)))
  let q ← IO.ofExcept (g.procedure "check_pool")
  let .ok (some (.framed src)) := catalog "check_pool" | throw (IO.userError "missing pool")
  let ⟨b,_⟩ ← IO.ofExcept (Framed.Body.certify src v.context g q)
  let plan ← IO.ofExcept (Framed.readProgram src q.decl.origin)
  let some site := plan.calls.find? (·.target.text == "order_rows") | throw (IO.userError "missing range")
  let inv ← IO.ofExcept (site.call b.script)
  let wrong := q.withCode (q.code.map fun ins => match ins with
    | .step (.object (.restore ..)) next _ => .jump next
    | _ => ins)
  let args := site.arguments.expanded.zip site.arguments.inputs
  let source := Frame.Expansion.source b
  let positions ← IO.ofExcept (Frame.Order.certify source wrong)
  if (Framed.Grants.inputs site inv (.ofPositions positions (.prepare source wrong)) args).isOk then
    throw (IO.userError "lost restoration of the full pool loan")

def ProgramTests.programs : IO Unit := do
  poolRange
  octetEditor
  framedCalls
  returnOrder
  inputOrder
  framedSyntax
  ownedArrayEdit
  recordABI
  mixed
  mixedProvider
  edits aliases [("copies","y = 0","y = 1"),("allocate","data,x,y","data,y,x")]
  edits window [("subview","[i..j]","[j..i]"),("cut","[i..j]","[j..i]")]
  edits slice [("part","data first count","data count first"),
    ("octet","view index u8","view index u16le"),("fresh","cells size","cells other")]
  edits scalars [("pair","x, y","y, x"),("agree","c = a","c = b"),("lookup","row.before","row.after")]
  specialized
  packages
  forwarding
  scheduling
  partitions
  snapshots
  skippedCleanup
  IO.println "Mixed controls, scalar and host reads, windows, specialized layouts and numeric packages passed."
