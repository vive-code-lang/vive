-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.CoreSyntax.Dispatch.Selection.Compiler
import ViveProofs.CoreSyntax.Policy.Origin.Reader
import ViveProofs.CoreSyntax.Ebnf.Original.Snapshot
import ViveProofs.CoreSyntax.Ebnf.Provider.Reference
import ViveProofs.CoreSyntax.Ebnf.Assembly.Reference
import ViveProofs.CoreSyntax.Composition.Prepared
import ViveProofs.CoreSyntax.Ebnf.StorageCall
import ViveProofs.CoreSyntax.File.Source

open ViveProofs

private def source (path : String) : IO Vive.Source.Module := do
  let m ← IO.ofExcept (CoreSyntax.File.certify (← IO.FS.readFile path) (some path))
  return m.val

private def body (m : Vive.Source.Module) := m.declarations.toList.flatMap (fun d => d.body.toList.map (·.words))

private def peerModule (file family header : String) (injected : Bool) : Except String Vive.Source.Module := do
  let source := s!"family {family}\n  {header}\n"
  let use_ := s!"instantiate {family}\n"
  if injected then
    let families ← Vive.Surface.Frame.declarationFamilies file source
    Vive.Source.parseCore use_ (some file) {templates := families}
  else Vive.Source.parseCore (source ++ use_) (some file)

-- Supply identical family text and file labels through the source API.
private def peerAccess (decl client : String) (injectedOwner injectedPeer : Bool) : Except String Vive.Core.Checked := do
  let owner ← peerModule "row.vive" "Owner" decl injectedOwner
  let peer ← peerModule "edit-row.vive" "Peer" client injectedPeer
  Vive.Compiler.check [owner,{peer with dependencies := ["row.vive"]}]

private def checkAssemblyChoice (pair : CoreSyntax.Composition.Reference sg cg) : IO Unit := do
  let supplied := "family Leaf({Mode}, {Kind}, {Pass}, {Fail}, {Stop})\n  a{Mode}/*λ*/p{Kind} leaf( # )\n" ++
    ") {Pass} - {Fail} -\n    target x86_64\n    | nop\n  e{Stop}\n  fn helper():word => 3\n" ++
    "instantiate Leaf(sm, roc, ok, err, nd)\n"
  discard <| IO.ofExcept (pair.readModule "selected assembly" supplied)
  if (pair.read "selected assembly" (supplied.replace "p{Kind}" "z{Kind}")).isOk then
    throw <| IO.userError "accepted an impossible assembly keyword"
  let clauses := "family Leaf({Section}, {ISA}, {Bit}, {Declaration}, {Mode}, {Writes})\n" ++
    "  asm fn worker x:word -> out:word\n    t{Section} {ISA} __SSE2__.1.edx.{Bit}\n" ++
    "    {Declaration} {Mode} x\n    {Writes} rax\n    | movq %[x], %[out]\n  end\n" ++
    "instantiate Leaf(arget, x86_64, 26, operand, scratch, clobber)\n"
  discard <| IO.ofExcept (pair.readModule "selected assembly clauses" clauses)
  if (pair.read "selected assembly clauses" (clauses.replace "t{Section}" "w{Section}")).isOk then
    throw <| IO.userError "accepted an impossible target keyword"
  if (pair.readModule "selected assembly clauses" (clauses.replace "64, 26," "64, 32,")).isOk then
    throw <| IO.userError "accepted an instantiated CPUID bit outside its register"
  let macro_ := "asm fragment Emit\n  .irpc ch,(\n    .byte 42\n  .endr\npub fn caller():word => 17\n"
  discard <| IO.ofExcept (pair.readModule "native macro" macro_)
  let arm := "asm/*λ*/proc clear( # )\n n?:word) ok n err -\n  target aarch64\n" ++
    "  instructions value:!v1.4s\n    movi @value, #0 // /*\n    umov %[n], v1.d[0]\nend/*\nasm fn hidden\n*/\n"
  discard <| IO.ofExcept (pair.readModule "clear" arm)
  if (pair.read "clear" (arm ++ "/*")).isOk then
    throw (IO.userError "accepted an unclosed source comment")
  let leaf ← IO.ofExcept (Vive.Source.parse arm (some "clear"))
  unless (body leaf).contains ["clobber","v1"] do throw (IO.userError "missing vector clobber")
  unless (body leaf).contains ["|","movi v1.4s, #0 // /*"] do throw (IO.userError "lost literal assembly punctuation")
  let choose := "family Select enabled\n  static if enabled\n    static for x in [0 7]\n" ++
    "      static if x != 0\n        asm fn value -> n:word\n          target x86_64\n          |> movq ${x}, %[n]\n        end\n" ++
    "  static else\n    asm fn value -> n:word\n      target x86_64\n      | movq $9, %[n]\n    end\n"
  let direct := "family Select enabled\n  asm fn value -> n:word\n" ++
    "    static selected := (\n      enabled)\n    static if (\n      selected)\n" ++
    "      static for x isa count in [7 sse2 2]\n        target x86_64 cpu.{isa}\n" ++
    "        clobber xmm[0..{count}]\n        |> movq ${x}, %[n]\n" ++
    "    static else\n      target x86_64\n      | movq $9, %[n]\n  end\n"
  for declaration in [choose,direct] do
    for (enabled,result) in [("true","7"),("false","9")] do
      let source := declaration ++ "instantiate Select " ++ enabled
      discard <| IO.ofExcept (pair.read "select" source)
      let selected ← IO.ofExcept (pair.prepare "select" source)
      let lines := ((CoreSyntax.Composition.generated source selected.out).splitOn "\n").map String.trim
      unless lines.filter (·.startsWith "|") == ["| movq $" ++ result ++ ", %[n]"] do
        throw <| IO.userError "wrong assembly declaration selected"
    if (pair.read "select" (declaration.replace "| movq $9" "|> movq ${x}")).isOk then
      throw <| IO.userError "assembly loop binding escaped into the other arm"

private def checkSelectedWord (pair : CoreSyntax.Composition.Reference sg cg) : IO Unit := do
  let frame := "family Build({Name}, T, op)
  frame {Name} value:T
  pub fn read(x:T=3):T = core(out)
    op out 17
    return ok
  end
  proc setValue(%{Name})
    value = read()?
instantiate Build(State,word,set)
pub fn caller():word
  value := 0
  invoke setValue(%State)?
  return value"
  discard <| IO.ofExcept (pair.readModule "family frame" frame)
  if (pair.readModule "family frame" (frame.replace "(State,word,set)" "(State,word,broken)")).isOk then
    throw <| IO.userError "accepted an invalid instruction in the selected role body"
  let schema := "family Layout part end
  pub fr{part} Pair first:word gap:vacant last:word
    end first last
    state live first last
instantiate Layout ame expose"
  discard <| IO.ofExcept (pair.readModule "bound frame clause" (schema.replace "fr{part}" "frame"))
  discard <| IO.ofExcept (pair.readModule "selected frame clauses" schema)
  if (pair.readModule "invalid selected clause" (schema.replace "ame expose" "ame unknown")).isOk then
    throw <| IO.userError "accepted an invalid frame clause after substitution"
  let prices := "family Prices verb table index
  pub {verb} table u16 index starts u8
    be\"AB\"
instantiate Prices table costs offsets
static for schema in [columns]
  table rates
    schema gain:f32
    1/2
pub fn price():word => word(costs[0])"
  discard <| IO.ofExcept (pair.readModule "bound table keywords" prices)
  if (pair.read "unknown table keyword" (prices.replace "schema gain" "{verb} gain")).isOk then
    throw <| IO.userError "a table keyword escaped its family"
  let projected := "family Paint(Name, share, stage, kind, verb)
  share stage kind Name verb color
    columns width:u8
    Red 17
instantiate Paint(Small, pub, static, codes, lookup)
pub fn caller():word => Small::Red.width + color(\"Red\")?"
  discard <| IO.ofExcept (pair.readModule "projected column margins" projected)
  let labels := "family Prices(tag, bits, fee)
  codes Cost lookup read by label{tag} columns label{tag}:bytes=.. cents:u{bits}={fee}
    One label{tag}: \"a\"
instantiate Prices(A,8,7)
pub fn main():word => read(\"a\")? + Cost::One.cents"
  discard <| IO.ofExcept (pair.readModule "computed columns and named override" labels)
  if (pair.read "unknown column binder" (labels.replace "columns label{tag}" "columns label{missing}")).isOk then
    throw <| IO.userError "a composed column name escaped its binders"
  if (pair.read "missing catalog indent" "codes Tags\n    columns width:u8\nRed 17").isOk then
    throw <| IO.userError "an unindented row cannot supply a catalog entry"
  let stored := "type Amount = word
packed wire-tag value:u24be
pub record slot-box<T>
  value:T
  derive copy forget

variant Reply = Row item:slot-box<Amount> | Empty
"
  discard <| IO.ofExcept (pair.readModule "physical type names" stored)
  if (pair.read "spaced hyphen" (stored.replace "slot-box" "slot - box")).isOk then
    throw <| IO.userError "a physical name cannot cross a space"
  let supplied := "family Packet kind part flag
  flag kind Box derive copy forget
    item:u8
  pub var{part} Row derive copy forget
    None
    Some payload:Box
  flag fn code():word => 7
instantiate Packet record iant pub"
  discard <| IO.ofExcept (pair.readModule "selected indented types" supplied)
  let zeroCall := "pub opaque record Count<T> read n:word derive copy forget zero(n: 17)
type Alias = Count<word>
pub fn caller():word = core(result)
  locals t:Alias
  call ..0<Count <word>> t ?
  read.place result t n
  return ok
end"
  discard <| IO.ofExcept (pair.readModule "zero constructor" zeroCall)
  if (pair.read "zero constructor" (zeroCall.replace "..0<Count <word>>" "..0<Alias,Alias>")).isOk then
    throw <| IO.userError "an empty constructor needs one type"
  let workers := "import std.channel
import std.transaction
proc send in @tx @txn:fresh ok @tx @txn:fresh err @tx @txn:fresh
  return ok
end
proc receive in @rx ok @rx err @rx
  return ok
end
pub proc probe in @tx @rx @txn:fresh ok @tx @rx @txn:fresh err @tx @rx @txn:fresh !{spawn}
  call send @tx - @txn:left ?
  parallel send @tx - @txn:left | receive - @rx -> done bad bad bad bad
done: return ok
bad: return err
end"
  discard <| IO.ofExcept (pair.readModule "empty worker slots" workers)
  let fork := workers.replace "parallel send @tx - @txn:left | receive - @rx -> done bad bad bad bad"
    "fork send receive @tx - @txn:left -> done bad"
  discard <| IO.ofExcept (pair.readModule "empty partition" fork)
  if (pair.read "empty worker with slot" (workers.replace "receive - @rx" "receive - n @rx")).isOk then
    throw <| IO.userError "an empty worker cut cannot also name a slot"
  let fields := "import model as m
proc read_fields(read x:m.Box read src:bytes) ok = err =
  locals n:word
  field n x m.Box.value
  bytes.read n src m.Header.first ?
  sext n n m.Header.extent
  return ok
end"
  discard <| IO.ofExcept (pair.read "imported fields" fields)
  if (pair.read "empty qualifier" (fields.replace "m.Box.value" "m..Box.value")).isOk then
    throw <| IO.userError "a field reference needs a complete qualifier"
  let part := "pub mobile record Chunk payload:buffer<u8>
pub mobile record Packet chunk:Chunk
proc check_part(read src:bytes) ok = err =
  locals n:word
  bytes.equal n src \"AB\"
  bytes.load n \"01\" n ?
  eq n 49 ?
  return ok
end
pub proc inspect(read p:ref<Packet> read count:word) ok = err =
  call check_part p.chunk.payload[1,count] ?
  return ok
end"
  discard <| IO.ofExcept (pair.readModule "projected byte input" part)
  let indexed := part.replace "call check_part p.chunk.payload[1,count] ?\n  return ok"
    "dispatch 0 in check_part with p.chunk.payload[1,count] -> yes no no\nyes: return ok\nno: return err"
  discard <| IO.ofExcept (pair.readModule "indexed byte input" indexed)
  if (pair.read "literal write" (part.replace "bytes.load n \"01\" n" "bytes.store \"01\" n n")).isOk then
    throw <| IO.userError "a byte literal cannot be a write target"
  if (pair.read "window path" (part.replace "p.chunk.payload" "p..payload")).isOk then
    throw <| IO.userError "a projected window needs a complete field path"
  for inputs in [" dst? count", "(dst? count:word,)"] do
    let checked := "places: word\npub proc read" ++ inputs ++ " -> dst ! dst\n" ++
      "  guard count > 0 or fail 9\n  return count"
    discard <| IO.ofExcept (pair.readModule "named frame slots" checked)
  let counts := "codes Flag = A B
family Build(Book, width=u8(3))
  record Cell data:array<u8,width> derive copy forget
  pub fn sizes():word => sizeof<array<`array`<u8,(width)>,2>>()
  pub fn alignment() -> n:word
    type.align(n,array<Cell,((Book)).len>)
  pub proc caller in n?:word ok = n err =
    type.size n array<array<Cell,((Book)).len>,(5 * 3 + Book.len)>
    bank: type.align n Cell[(Book).len + 2]
    return ok
  end
instantiate Build(Flag)"
  discard <| IO.ofExcept (pair.readModule "array counts" counts)
  for term in ["3 + Book.len", "(Book).len + 2"] do
    if (pair.read "array counts" (counts.replace term "3 +")).isOk then
      throw <| IO.userError "accepted a missing operand in an array extent"
  discard <| IO.ofExcept (pair.readModule "ambient arithmetic"
    "ambient fn adjust = f64.native_expr x0 * 2 + 9.6")
  let keywords := "fn pass(n:word):word => n
family Make(bind,mode,head,arrow)
  pub fn answer():word
    f bind mode head(x:word):word arrow x
    static for select choose in [static for]
      select choose v in [7]
        return f(pass(select choose j in [v] arrow j)?)?
instantiate Make(:=,move,fn,=>)"
  discard <| IO.ofExcept (pair.readModule "local worker keywords" keywords)
  if (pair.read "unbound arrow" (keywords.replace "arrow x" "other x")).isOk then
    throw <| IO.userError "an expression body needs a literal or supplied arrow"
  let privateWord := "fragment Read(place dst)
  `fn` := 17
  value := fn(x:word):word => x
  `scope` := value(`fn`)?
  scope
    dst = scope
namespace
  pub fn caller():word
    result := 0
    expand Read(result)
    return result"
  discard <| IO.ofExcept (pair.readModule "private contextual words" privateWord)
  let bounds := "family Bounds({Name}, high)\n  pub domain {Name} = 0..=high\n" ++
    "instantiate Bounds(Size, 17)\npub fn caller():word => word(Size.max)"
  discard <| IO.ofExcept (pair.readModule "selected domain" bounds)
  if (pair.read "selected domain" (bounds.replace "..=high" "..=free")).isOk then
    throw <| IO.userError "an unbound name supplied a domain limit"
  let predicate := "family Build({Relation}, Name)\n  static if 4 {Relation} 3\n" ++
    "    pub fn Name(x:word):word\n      static for (test, value) in [(==, 8), (!=, 11)]\n" ++
    "        if x test value\n          return 17\n      return 0\ninstantiate Build(>, compare)\n"
  discard <| IO.ofExcept (pair.readModule "selected comparison" predicate)
  if (pair.read "selected comparison" (predicate.replace "4 {Relation} 3" "4 Relation 3")).isOk then
    throw <| IO.userError "a braced formal supplied a bare comparison operator"
  let update := "pub fn caller():word\n  cells := [5, 1]\n  static for op in [+]\n" ++
    "    delta_{(1) op 1} := 12\n    if 5 in 1 {op} 2..7\n      cells[0] op = delta_2\n  return cells[0]\n"
  discard <| IO.ofExcept (pair.readModule "selected numeric operations" update)
  let text := "fragment Inc(place n)\n  ..body\n  n += 1\n" ++
    "fragment Run(syntax issue, place n)\n  issue Inc(n)\n    ..body\n" ++
    "family Build(declare, {op})\n  pub fn caller(n:word):word\n    declare temp:word\n    temp = n\n" ++
    "    ex{op} Run(expand, temp\n)\n      temp += 2\n    return temp\ninstantiate Build(let, pand)\n"
  discard <| IO.ofExcept (pair.readModule "selected" text)
  if (pair.readModule "selected" (text.replace "(let, pand)" "(let, bad)")).isOk then
    throw <| IO.userError "accepted an invalid statement after expanding its keyword"
  for (before,after) in [("syntax issue","issue"),("ex{op}","op"),("ex{op}","ex {op}"),("ex{op}","ex{missing}")] do
    if (pair.read "selected" (text.replace before after)).isOk then
      throw <| IO.userError s!"accepted unbound statement keyword with '{after}'"

private def checkSelectedFunction (pair : CoreSyntax.Composition.Reference sg cg) : IO Unit := do
  let text := "signature Step(x:u8)\nfamily Make(head, Name, Shape, Sig)\n" ++
    "  head {Name}<{Shape}:integer>:{Sig}:word => word(x) +% sizeof<{Shape}>()\n" ++
    "instantiate Make(fn, plus, T, Step)\npub fn caller():word\n  n := 0\n" ++
    "  static for {tail} Sig in [\n    (n, Step)\n  ]\n" ++
    "    run_{tail} := f{tail}:Sig:word => plus<u16>(x)?\n    n = run_{tail}(8)?\n  return n\n"
  discard <| IO.ofExcept (pair.readModule "worker" text)
  let outside := text.replace "  return n" "  g := f{tail}:Step:word => word(x)\n  return n"
  if (pair.read "worker" outside).isOk then
    throw <| IO.userError "local worker keyword escaped its loop"

private def checkSelectedFrame (pair : CoreSyntax.Composition.Reference sg cg) : IO Unit := do
  let exits := "family Choose({Visible}, {Cost}, {Input}, {Pass}, {Fail}, {Branch}, {Target})\n" ++
    "  {Visible} proc read {Cost} {Input} x:word out?:word {Pass} = out {Fail} =\n" ++
    "    stage {Target}\n    lt x 99 e{Branch} refused\n    dup out x\n    return {Pass}\n" ++
    "  refused: return {Fail}\n  end\ninstantiate Choose(pub, cold, in, ok, err, lse, results)\n"
  discard <| IO.ofExcept (pair.readModule "selected continuations" exits)
  if (pair.read "selected continuations" (exits.replace "e{Branch}" "z{Branch}")).isOk then
    throw <| IO.userError "accepted an impossible edge keyword"
  let worker := "family Build({Op}, {Local}, {Stop}, {Trap}, {Plan}, Name)\n" ++
    "  pub proc Name(x:word out?:word) ok = out err =\n    {Plan} 16\n    {Local} temp:word\n" ++
    "    lt x 99 else failed\n    a{Op} temp x 1\n    dup out temp\n    return ok\n" ++
    "  failed:\n    {Trap}\n  e{Stop}\n  fn helper():word => 3\n" ++
    "instantiate Build(dd, locals, nd, fault, tabulate, read)\npub fn caller():word => read(8)?\n"
  discard <| IO.ofExcept (pair.readModule "selected operations" worker)
  for bad in ["zz{Op}","a{Missing}"] do
    if (pair.read "selected operations" (worker.replace "a{Op}" bad)).isOk then
      throw <| IO.userError s!"accepted unresolved operation {bad}"
  if (pair.readModule "selected operations" (worker.replace "Build(dd," "Build(ddd,")).isOk then
    throw <| IO.userError "accepted the instantiated instruction addd"
  let text := "family Build({Head}, Kind, Mode, {slot}, {Cell})\n  Kind {Cell} = word\n" ++
    "  pub Mode read<T>(x:T # )\n    {slot}?:T) ok = {slot} err =\n" ++
    "  pub pr{Head} worker(x:{Cell} # )\n    {slot}?:{Cell}) ok = {slot} err =\n" ++
    "    lt x 100 else refused\n    dup {slot} x\n    return ok\n" ++
    "  refused:\n    return err\n  end\n  bind read<{Cell}> worker\n" ++
    "instantiate Build(oc, type, method, out, Cell)\npub fn caller():word => read<Cell>(9)?\n"
  discard <| IO.ofExcept (pair.readModule "selected frame" text)
  for (before,after) in [("pr{Head}","pr {Head}"),("x:{Cell}","x:{unknown}")] do
    if (pair.read "selected frame" (text.replace before after)).isOk then
      throw <| IO.userError s!"accepted an unbound frame word '{after}'"

private def checkMethod (r : CoreSyntax.Composition.Reference sg cg) : IO Unit := do
  let pair := "../../core/bench/slice-chunks/mutable/pair-binding.vive"
  let text ← IO.FS.readFile pair
  discard <| IO.ofExcept (r.read pair text)
  let reference := r.storage
  discard <| IO.ofExcept (reference.readSnapshot (← Vive.Source.load pair))
  let heads := (← IO.ofExcept (Vive.Source.parse text (some pair))).declarations
  let some method := heads.find? (CoreSyntax.Ebnf.methodStart ·.header.words) | throw <| IO.userError "missing method"
  let some binding := heads.find? (·.header.words.head? == some "bind") | throw <| IO.userError "missing binding"
  discard <| IO.ofExcept (reference.readMethod method)
  discard <| IO.ofExcept (reference.readBinding {} pair (Vive.Frontend.locatedLine pair binding.header))

run_cmd
  for (decl,client) in [
    ("pub opaque record Row open in edit-row.vive value:word", "fn read(row:&Row) -> value:word => row.value"),
    ("fn pick open in edit-row.vive x:word -> y:word => x", "fn read(x:word) -> y:word\n    invoke pick x y ?")] do
    let test := peerAccess decl client
    discard <| IO.ofExcept (test false false)
    if (test true false).isOk then throwError "an injected declaration granted a sibling access"
    if (test false true).isOk then throwError "an injected declaration used the grant"

private def checkTemplates (pair : CoreSyntax.Composition.Reference sg cg) : IO Unit := do
  for path in ["../../core/tests/integration/typed_modules/places.vive",
               "../../core/spec/examples/typed-grants.vive","../../core/spec/examples/grouped-provider.vive"] do
    discard <| IO.ofExcept (pair.read path (← IO.FS.readFile path))
  let label := "signature Row(left:word)\nfn first(..r:Row) -> out:word = core\n" ++
    "  set out r.left\n  return ok\nend\npub fn test():word\n  n := 0\n" ++
    "  static for key in [left]\n    n = first(r.{key}\n      : 7)?\n  return n\n"
  discard <| IO.ofExcept (pair.read "bound label" label)
  discard <| IO.ofExcept (pair.prepare "bound label" label)
  let receiver := "pub dynamic `Port`(self)\n  fn `read`():word\n"
  discard <| IO.ofExcept (pair.read "receiver" receiver)
  let interleaved := "pub proc next cold [deadlock_free](scratch? n:word):word => n +% 1\n" ++
    "signature Input<T>(x:T)\nfn value:Input:T => x\nfn named:Input -> y:T => x\n" ++
    "signature Slots(n y?:word)\nproc pick:Slots ok(n,y) err(n)\n  y = n\n"
  discard <| IO.ofExcept (pair.read "interleaved" interleaved)
  discard <| IO.ofExcept (pair.prepare "interleaved" interleaved)
  let roles := "pub policy fn next(result:word):word = core(out)\n"
  let block := roles ++ "  add out result 1\n  return ok\nend\n"
  discard <| IO.ofExcept (pair.read "roles" block)
  if (pair.read "roles" roles).isOk then throw <| IO.userError "missing Core instruction block"
  let quoted := "record Row n:word derive copy forget\nfn next(n:word):word => n + 1\n" ++
    "pub fn read(`else`:&Row):word = core(out)\n  call next `else`.n out else refused\n" ++
    "  return ok\nrefused:\n  return err\nend\n"
  for name in ["`else`","`true`","`false`"] do
    discard <| IO.ofExcept (pair.read "quoted" (quoted.replace "`else`" name))
  for (directive, arg) in [("{setting}: u8", "places"), ("s{setting}: x:u8", "ignature")] do
    discard <| IO.ofExcept (pair.readModule "supplied place default" ("family Build setting\n  " ++
      directive ++ "\n  pub fn worker(x) -> y:word => word(x)\ninstantiate Build " ++ arg))
  let supplied := "family Steps name\n  places: word\n  pub fn name x -> y = core\n" ++
    "instantiate Steps next\n  add y x 1\n  return ok\nend\n"
  discard <| IO.ofExcept (pair.read "steps" supplied)
  discard <| IO.ofExcept (pair.prepare "steps" supplied)
  if (pair.prepare "steps" (supplied.replace "end\n" "")).isOk then
    throw <| IO.userError "unclosed supplied worker"
  let comment := "proc run(slot:word) ok(=) err(=)\n  /*\nend\n  */\n  return\n"
  discard <| IO.ofExcept (pair.read "comment" comment)
  let propagate := "proc test in a:word ok = err =\n  eq a a ?\nelse: return ok\nend"
  discard <| IO.ofExcept (Vive.Compiler.fromSource propagate)
  if (Vive.Compiler.fromSource (propagate.replace "eq a a ?" "eq a a -> ?")).isOk then
    throw <| IO.userError "a malformed branch target became a branch to the source label named else"
  let requests := "import std.channel
record Box part:word data:owner
proc send in box:Box target:owner count?:word @tx ok box target count err box target
  save box.part 73
  views box.data seq (skip) (
    skip) else failed
  copy target 0 box.data 0 box.part else failed
  channel.try-send box.part else failed
  restore count box.part else failed
  channel.close-tx
  return ok
failed: channel.close-tx
  return err
end"
  discard <| IO.ofExcept (Vive.Compiler.fromSource requests)
  discard <| IO.ofExcept (pair.read "requests" requests)
  if (pair.read "requests" (requests.replace "save box.part 73" "save box.part 0x49")).isOk then
    throw <| IO.userError "expected a decimal word or place in a bank operand"
  let siblings := "../../core/spec/examples/storage-live-sibling-view.vive"
  let worker ← IO.FS.readFile siblings
  discard <| IO.ofExcept (pair.read siblings worker)
  if (pair.read siblings (worker.replace "slice.view view left ?" "slice.view 0 left ?")).isOk then
    throw <| IO.userError "accepted a numeric destination for slice.view"
  let banks := "static table Banks
  xmm sse2
static for bank isa in Banks
  static for i in ..2
    asm fn clear_{i} -> value:word
      target x86_64 cpu.{isa}
      clobber {bank}[0..2]
      |> pxor %%{bank}{i}, %%{bank}{i}
      |> movq %%{bank}{i}, %[value]
    end"
  discard <| IO.ofExcept (pair.read "banks" banks)
  discard <| IO.ofExcept (pair.prepare "banks" banks)
  for wrong in [banks.replace "clear_{i}" "clear_{other}", banks.replace "[0..2]" "[2..0]"] do
    if (pair.read "banks" wrong).isOk || (pair.prepare "banks" wrong).isOk then
      throw <| IO.userError "accepted an unbound worker name or invalid clobber range"
  let tableFile := "../../core/tests/integration/source_forms/table_rows/data.vive"
  let literal ← IO.FS.readFile tableFile
  discard <| IO.ofExcept (pair.read tableFile literal)
  let tables ← IO.ofExcept (Vive.Source.parse literal (some tableFile))
  for d in tables.declarations do discard <| IO.ofExcept (pair.storage.readTable d)
  let sourceTemplate := "static for (name, bits, cell) in [
  (small, 8, \"a b\"), (wide, 16, 4)
]
  table labels_{name} u{bits}
    cell
  fn mask_{name}(edit sample:word)
    sample &= 7
  map apply_{name} u8 u16le mask_{name}"
  discard <| IO.ofExcept (pair.read "tables" sourceTemplate)
  unless @decide _ (CoreSyntax.Composition.Template.verified pair.closed pair.storage.rules "tables" sourceTemplate) do
    throw <| IO.userError "the emitted storage declarations must derive on the same trees as their templates"
  let binding := "# Generated lookup
module methods
pub opaque record Row derive zero
  index:word
method lookup<T>(value:T # )
  result?:word) ok value result err =
family Bind prefix
  fn {prefix}_get(value:word) -> result:word => value
  bind {prefix}<word> {prefix}_get
instantiate Bind lookup"
  discard <| IO.ofExcept (pair.read "method family" binding)
  discard <| IO.ofExcept (pair.prepare "method family" binding)
  discard <| IO.ofExcept (pair.readModule "named after catalog" ("codes Tags\n  module fake\n" ++ binding))
  if (pair.read "two modules" ("module extra\n" ++ binding)).isOk then
    throw <| IO.userError "a second module header cannot open another declaration interval"
  if (pair.read "unbound method" (binding.replace "{prefix}<word>" "{other}<word>")).isOk then
    throw <| IO.userError "a generated method name must use a bound parameter"
  let missing := sourceTemplate.replace "16, 4" "16, missing"
  if @decide _ (CoreSyntax.Composition.Template.verified pair.closed pair.storage.rules "tables" missing) then
    throw <| IO.userError "the second substitution produces a table entry outside the Core grammar"
  for name in ["float_to_int", "byte_translate", "int32_rows", "f32_integral_rows"] do
    let path := s!"../../core/std/native/{name}.vive"
    discard <| IO.ofExcept (pair.read path (← IO.FS.readFile path))
  for name in ["binary16_rows", "float16_rows_api", "float16_rows", "native/bfloat16_rows", "strided_range"] do
    let files ← Vive.Source.loadEntry s!"../../core/std/{name}.vive" [] (retainReaderTypes := true)
    let (path,source) := files.texts.head!
    let imports := files.frameImports.getD path {}
    let some reader := files.readerInputs? | throw (IO.userError s!"missing reader inputs for {path}")
    discard <| IO.ofExcept (pair.read path source)
    let actual ← IO.ofExcept (pair.prepare path source imports.templates (codes := reader.imports.getD path {}))
    let cached := files.preparedFrames.getD path {}
    unless actual.out.map (·.source) == cached.expansion.map (·.source) do
      throw <| IO.userError s!"different expansion of {name}"
  for (name,old,bad) in [("lanes","{instruction}","{absent}"),
                          ("memory_inputs","static for i in","static for in")] do
    let path := "../../core/tests/integration/native_assembly/" ++ name ++ ".vive"
    let raw ← IO.FS.readFile path
    discard <| IO.ofExcept (pair.read path raw)
    discard <| IO.ofExcept (pair.prepare path raw)
    if (pair.read path (raw.replace old bad)).isOk then
      throw <| IO.userError s!"accepted malformed assembly template in {name}"
  checkAssemblyChoice pair
  checkSelectedWord pair
  checkSelectedFunction pair
  checkSelectedFrame pair
  let sha := "../../core/std/native/sha256.vive"
  let original ← IO.FS.readFile sha
  discard <| IO.ofExcept (pair.read sha original)
  let expanded ← IO.ofExcept (pair.prepare sha original)
  if expanded.out.isNone then throw <| IO.userError "expected expansion of the round constants"
  let broken := original.replace "target aarch64" "clobber x0\n  target aarch64"
  if (pair.read sha broken).isOk then throw <| IO.userError "clobber before the first target"

run_cmd
  let markdown ← IO.FS.readFile "../../core/spec/SPEC.md"
  let grammar ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let pair ← IO.ofExcept (CoreSyntax.Composition.link grammar markdown)
  checkTemplates pair
  let reference := pair.storage
  unless decide (CoreSyntax.Ebnf.StorageProc.Directive reference.rules ["locals","`else`","x:word"]) do
    throwError "missing quoted local slot in a role body"
  let trapped := "proc trapped in a:owner b:owner ok - err -\n  unwind a b\n  fault\nend\n"
  for valid in ["unwind a b", "unwind { a b }", "unwind { a = b }"] do
    discard <| IO.ofExcept (reference.readDocument (trapped.replace "unwind a b" valid))
  for malformed in ["unwind", "unwind { }", "unwind { a", "unwind { { a } }", "unwind { a = }", "unwind { = b }",
      "unwind pair..right", "unwind { pair.right = a }"] do
    if (reference.readDocument (trapped.replace "unwind a b" malformed)).isOk then
      throwError "invalid unwind order {malformed}"
  for row in [["unwind","pair.right","pair","one"], ["unwind","b","{","`else`","=","a","}"]] do
    unless decide (CoreSyntax.Ebnf.StorageProc.Row reference.rules row) do
      throwError "missing unwind place in {row}"
  let imports := "import b.vive\nimport ../a.vive\nimport detail/step.vive as step\n"
  discard <| IO.ofExcept (reference.readDocument (imports ++ "proc run in - ok - err -\n  return ok\nend\n"))
  discard <| IO.ofExcept (pair.read "group" "pub import b (start, stop)\nimport \"../a.vive\" as a\nimport detail.step as step\nfn run()\n  return\n")
  if (reference.readDocument "import no.path\n").isOk then throwError "expected file names or paths"
  let template := "pub fragment Increase syntax x\n  {x} += 1"
  let library ← IO.ofExcept (pair.readModule "increment" template)
  unless library.prepared matches .trivia _ do
    throwError "expected no remaining declarations in an uninstantiated fragment"
  for bad in [template.replace "+= 1" "+=", "# Empty source"] do
    if (pair.readModule "invalid" bad).isOk then throwError "expected a complete original program"
  let orders := "../../core/std/byte_layouts.vive"
  let declared ← IO.FS.readFile orders
  discard <| IO.ofExcept (pair.read orders declared)
  let verified := fun src => @decide _ (CoreSyntax.Composition.Template.verified pair.closed pair.storage.rules orders src)
  let maps := "static for width in [16 24]\n  pub map row_{width} u{width}le u8 mapper\n"
  unless verified maps do throwError "expected both static rows to supply byte codecs"
  if verified (maps.replace "16 24" "16 128") then throwError "expected an invalid byte codec"
  for file in ["named-byte-fields", "scalar-field-snapshot", "storage-layout-family"] do
    let path := "../../core/spec/examples/" ++ file ++ ".vive"
    discard <| IO.ofExcept (pair.read path (← IO.FS.readFile path))
  if (pair.read "overlap" "pub bytefields Header 8 kind:u8@0 length:u32be@0\n").isOk then
    throwError "public byte fields must be disjoint"
  let family ← Vive.Source.load "../../core/spec/examples/storage-layout-family.vive"
  let workers ← IO.ofExcept (reference.readMaps (← IO.ofExcept family.modules))
  if (workers.val.filter (·.byteMap.isSome)).length != 4 then throwError "expected four byte orders"
  discard <| IO.ofExcept (CoreSyntax.Ebnf.StorageCall.Forms.link reference.rules)
  unless decide (CoreSyntax.Ebnf.StorageCall.Variant.Linked reference.rules) do
    throwError "the typed variant branches must match the maintained grammar"
  for call in ["call nested<db.Item<word>> view[pos,n] 1 => result -> joined",
               "call write_read dst \"[é\\0\"[offset,2] result ?",
               "match call find_x row.pair.first else refuse with Missing -> none | Present x -> yes",
               "window.call visit<T> xs first count ticket -> left right",
               "ranges.call visit<T,U> xs 0 cut cut n state -> left right"] do
    unless decide (CoreSyntax.Ebnf.StorageCall.Source reference.rules (Vive.Source.tokens call)) do
      throwError "missing typed call '{call}'"
  for call in ["call visit input [ pos , n ] ?", "window.call visit xs 0 else fail",
               "ranges.call visit xs 0 a b else fail"] do
    if decide (CoreSyntax.Ebnf.StorageCall.Source reference.rules (Vive.Source.tokens call)) then
      throwError "accepted malformed typed call '{call}'"
  let destination ← Vive.Source.load "../../core/std/tests/sync/destinations.vive"
  discard <| IO.ofExcept (CoreSyntax.Policy.Origin.fromFiles destination)
  let modules ← IO.ofExcept destination.modules
  let operations := (modules.flatMap body).map fun words => (Vive.Source.statement words).2
  let some (op :: _ :: args) := operations.find? (fun ws => (ws.headD "").startsWith "call.permit[")
    | throwError "missing destination policy"
  discard <| IO.ofExcept (reference.readLimit op (args.takeWhile CoreSyntax.Decode.operand))
  let ordinary := fun (path : String) => do
    let text ← IO.FS.readFile path
    discard <| IO.ofExcept (pair.read path text)
    let m ← IO.ofExcept (Vive.Source.parse text (some path))
    -- The Core grammar sees the resolved protocol or file edge at each import.
    let mut rows := (text.splitOn "\n").toArray
    for d in m.declarations do
      if d.words.head? == some "import" then
        rows := rows.set! (d.header.number-1) (String.intercalate " " d.words)
    discard <| IO.ofExcept (reference.readDocument ("\n".intercalate rows.toList))
    return m
  let split ← ordinary "../../core/examples/split-view.vive"
  let lines := body split
  let some words := lines.find? (·.head? == some "views") | throwError "missing split-view instruction"
  let some _ := Grammar.search reference.rules CoreSyntax.Ebnf.vocabulary (.ref "instruction") words
    | throwError "split-view instruction does not derive from the Core EBNF"
  let servicePath := "../../core/examples/service.vive"
  let service ← ordinary servicePath
  discard <| IO.ofExcept (reference.readSnapshot (← Vive.Source.load servicePath))
  let verbs := CoreSyntax.SystemOp.families.flatMap CoreSyntax.SystemOp.Family.verbs
  let mut procedures := 0
  let mut system := 0
  let mut examples := [split,service]
  for path in ["examples/dispatch.vive","examples/dispatch-miss.vive","examples/handoff.vive","bench/native/callback.vive"] do
    examples := (← ordinary ("../../core/" ++ path)) :: examples
  for path in ["examples/dispatch.vive","examples/dispatch-miss.vive","bench/native/callback.vive"] do
    let files ← Vive.Source.load ("../../core/" ++ path)
    discard <| IO.ofExcept (CoreSyntax.Dispatch.Selection.fromFiles files)
  let indexed ← IO.FS.readFile "../../core/examples/dispatch.vive"
  discard <| IO.ofExcept (CoreSyntax.Dispatch.Selection.fromSource
    (indexed.replace "in write7 write11" "in write7/* other */write11"))
  let tail := "proc pass in a:word ok a:word err -\n  tail finish a\nend\nproc finish in b:word ok b:word err -\n  branch done bad\ndone: return ok\nbad: fault\nend"
  discard <| IO.ofExcept (reference.readOriginal tail)
  discard <| IO.ofExcept (reference.readDocument tail)
  for m in (← IO.ofExcept (Vive.Source.parse tail)) :: examples do
    for d in m.declarations do
      if d.procedure.isSome then
        discard <| IO.ofExcept (reference.readProcedure d)
        procedures := procedures + 1
    let ds ← IO.ofExcept (Vive.Frontend.declarations [m])
    for p in ds.program.procs do
      for line in p.body do
        let args := line.words.takeWhile CoreSyntax.Decode.operand
        if verbs.contains (args.headD "") then
          discard <| IO.ofExcept (reference.readSystem ds.program p args)
          system := system + 1
  for input in ← IO.ofExcept (Vive.Frontend.parseInputs [service]) do
    for proc in input.procs do
      let .code p := proc.worker | throwError "expected a service procedure"
      discard <| IO.ofExcept (reference.readGrants input.imports p.frame)
  let protocol := ((body service).map (Vive.Source.statement · |>.2)).filter fun ws =>
    let head := ws.headD ""
    head == "fork" || head.contains '.' && (Vive.Std.Library.resolve (head.splitOn ".").head!).isOk
  for line in protocol do
    let some _ := Grammar.search reference.rules CoreSyntax.Ebnf.vocabulary (.ref "instruction") line
      | throwError "protocol instruction does not derive from the Core EBNF: {line}"
  let path := "../../core/spec/examples/projected-owned-value.vive"
  let packed := body (← IO.ofExcept (Vive.Source.parse (← IO.FS.readFile path) (some path)))
  let some (_ :: slots) := packed.find? (·.head? == some "locals") | throwError "missing projection locals"
  for word in slots do
    discard <| IO.ofExcept (reference.readSlot {} [] path word)
  let point := "../../core/spec/examples/host.vive"
  let nominal ← IO.ofExcept (reference.readSnapshot (← Vive.Source.load point))
  let held := "pub opaque record Held dispose via release id:word\n" ++
    "proc release in id:word ok = err =\n  return ok\nend\n"
  discard <| IO.ofExcept (pair.read "held" held)
  discard <| IO.ofExcept (Vive.Compiler.fromSource held)
  if (Vive.Compiler.fromSource (held.replace "via release" "c via:release")).isOk then
    throwError "a C disposer cannot name an encoded worker"
  let fieldPath := "../../core/spec/examples/named-byte-fields.vive"
  let some first := (← IO.FS.lines fieldPath)[0]? | throwError "missing bytefields declaration"
  let layout ← IO.ofExcept (reference.readByteFields first)
  let schema := "../../core/spec/examples/structural-frame.vive"
  discard <| IO.ofExcept (reference.readFrames (← IO.FS.readFile schema) (some schema))
  for path in [schema,"../../core/spec/examples/structural-frame-cleanup.vive"] do
    discard <| ordinary path
  -- A malformed field should still locate its header when no scope is needed.
  for marker in ["", "pub "] do
    let .error msg := Vive.Source.parseCore ("\n" ++ marker ++ "frame Broken 42:word") (some "bad")
      | throwError "accepted an invalid field"
    unless msg.startsWith "bad:2:" do throwError "lost the frame field location: {msg}"
  let file := "../../core/tests/integration/native_assembly/main.vive"
  let frames ← IO.ofExcept (reference.readFrames (← IO.FS.readFile file) (some file))
  let asm ← source file
  let some d := asm.declarations.find? (·.words.head? == some "asm") | throwError "missing assembly leaf"
  let printed := fun (d : Vive.Source.Declaration) =>
    {d.header with content := .text (Vive.Source.sourceHeader d.headerWords)}
  let locate := Vive.Frontend.locatedLine file
  discard <| IO.ofExcept (reference.readAssembly (locate (printed d)) (d.body.map locate))
  let owner := "pub opaque record Page address via:word\ntype Handle = ref<Page>\n"
  let logical := "pub extern region fn window(edit p:Page) -> data:mutbytes@p = address via"
  let shared := "extern region fn rows(p:Handle) -> data:slice<bytes>@p = address via"
  for decl in [logical,shared] do
    let row := (← IO.ofExcept (Vive.Surface.Frame.Logical.header "sample" none 1 decl)).declaration
    discard <| IO.ofExcept (reference.readProvider (printed row))
    for source in [decl,String.intercalate " " (printed row).words] do
      discard <| IO.ofExcept (Vive.Compiler.fromSource (owner ++ source))
  if (Vive.Compiler.fromSource (owner ++ logical.replace "edit " "")).isOk then
    throwError "inferred an edit for a logical declaration"
  let mut providers := 0
  for path in ["../../core/std/sync.vive","../../core/tests/integration/open_interface/decoder.vive",
               "../../core/tests/integration/foreign_callback/loans.vive",
               "../../core/tests/integration/packages/header/lib.vive"] do
    let snapshot ← Vive.Source.load path
    for unit in ← IO.ofExcept snapshot.modules do
      for d in unit.declarations do
        if d.words.head? == some "extern" then
          discard <| IO.ofExcept (reference.readProvider (printed d))
          providers := providers + 1
  if providers == 0 then throwError "missing provider headers"
  for path in ["../../core/tests/integration/place_values/policy.vive", "../../core/spec/examples/structural-frame-cleanup.vive"] do
    discard <| IO.ofExcept (reference.readSnapshot (← Vive.Source.load path))
  checkMethod pair
  IO.println s!"Checked {providers} providers, nominal headers ({nominal.val.records.length}), method and binding syntax, the destination effect policy, named frame declarations ({frames.val.length}), {layout.val.fields.length} byte fields, split-view syntax, {examples.length + 3} complete ordinary documents, {procedures} complete workers, {system} typed System operations, {protocol.length} protocol instructions and {slots.length} typed slots using {reference.rules.length} Core EBNF productions."
