-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module.Reader
import ViveProofs.Grammar.Edition
import ViveProofs.Grammar.Modules
import ViveProofs.Parser.Logical.Certificate
import ViveProofs.Parser.Declarations.Domain
import ViveProofs.Parser.Layout.Emission.InlineSyntax
import ViveProofs.Parser.Layout.Emission.Update
import ViveProofs.Parser.Family.Grammar.Checked

/-! Check each maintained program and the productions used by the parser.
    Replay the source, AST and EBNF certificates on logical expressions.
    The two uses of a double angle distinguish a type close from a shift. -/
open ViveProofs

private def grammarCases : IO (Array System.FilePath) := do
  let root : System.FilePath := "../.."
  let mut files := #[]
  for f in ← System.FilePath.readDir (root / "surface/spec/examples") do
    if f.path.extension == some "vive" then files := files.push f.path
  let manifest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (root / "docs/spec/compatibility.json")))
  for fixture in ← IO.ofExcept (manifest.getObjValAs? (Array Lean.Json) "fixtures") do
    if (fixture.getObjValAs? Bool "grammar").toOption == some true then
      files := files.push (root / (← IO.ofExcept (fixture.getObjValAs? String "path")))
  return files

private def checkTables (grammar : Grammar.Rules) : IO Unit := do
  let indexed := "codes Cell = Low High\nfn peak(src:bytes) -> out:word\n  return max(src.u8[Cell::Low] src.u8[Cell::High])"
  let indexedRows := "pub fn caller():word
  data := [8, 9]
  total := 0
  static for cell in [
    data[
      0
    ],
    data[1],
  ]
    total +%= cell
  return total"
  for (name,source) in [("indexed operands",indexed),("indexed rows",indexedRows)] do
    discard <| IO.ofExcept (Vive.Source.parse source)
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" name source .logical)
  let forms ← IO.ofExcept (Parser.Family.Form.staticSchema grammar)
  let table := #["static for (x,", "  y) in [", "  (2,", "  3), (5, 7),", "]"]
  discard <| IO.ofExcept (Parser.Family.Form.checkTable forms.down "pairs" table 0 (by decide))
  let plain := #["static for x y in [", "  a 3, b 7, i8(-128) -1,", "]"]
  discard <| IO.ofExcept (Parser.Family.Form.checkTable forms.down "grouped pairs" plain 0 (by decide))
  let members := fun binder rows => Grammar.recognize grammar "generated-row" "member list"
    ("static for " ++ binder ++ " in " ++ rows ++ "\n  X") .logical
  for rows in ["[a\n  b]", "[\n  a b]", "[a b\n]"] do
    for binder in ["key","`in`","i, `in`"] do
      discard <| IO.ofExcept (members binder rows)
  if (members "key" "[a b,\n]").isOk then throw (IO.userError "a trailing comma needs both line breaks")
  for header in ["static for i in Wire.Fields", "static for field i in Wire.Fields(..)",
                 "static for i in ..3", "static for pos, i in 2..5",
                 "static for n in [Span::Last.stop Span::First.mask]",
                 "static for i in Span::First..Span::Last.limit", "static for i in (skip + 1)..Color.len",
                 "static for i in ..(if n then n - 1 else 0)"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "static-header" "row selectors" header .mixed)

private def logicalCases (grammar : Grammar.Rules) : Lean.Elab.Command.CommandElabM Unit := do
  discard <| IO.ofExcept (Grammar.supply grammar Parser.Declarations.domainShapes)
  let cases ← grammarCases
  for path in cases do
    discard <| IO.ofExcept (Grammar.recognize grammar "program" path.toString (← IO.FS.readFile path) .logical)
  IO.println s!"Checked Surface syntax for {cases.size} sources using {grammar.length} EBNF productions."

  let endpoint := fun low =>
    Grammar.recognize grammar "frame-type-arguments" "range" ("<range<" ++ low ++ ",255,i16>>") .mixed
  discard <| IO.ofExcept (endpoint "-i8(-128)")
  for bad in ["word()","word(1+2)","visit(3)"] do
    if (endpoint bad).isOk then throwError "expected a complete integer endpoint"

  let capture := "extern c noescape fn walk(src:bytes, edit dst:mutbytes) = scan via "
  let callback := fun args => Grammar.recognize grammar "logical-provider" "callback" (capture ++ args) .logical
  discard <| IO.ofExcept (callback "visit(src, dst)")
  for bad in ["visit()", "visit(src,)", "visit(src, dst]", "api.word(1)"] do
    if (callback bad).isOk then throwError "expected complete, nonempty callback captures"
  let fields := fun keys => Grammar.recognize grammar "logical-type-decl" "child fields"
    ("record Window bounds(" ++ keys ++ "):Span") .logical
  discard <| IO.ofExcept (fields "*")
  for bad in ["* first", "first *", ""] do
    if (fields bad).isOk then throwError "expected a lone * or a nonempty list of field names"
  for decl in ["record Pixel ..Channels:u8", "record Pixel\n  read order ..Image.Channels:u8 tag:u32"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-type-decl" "field group" decl .logical)
  if (Grammar.recognize grammar "logical-type-decl" "missing group type" "record Pixel ..Channels" .logical).isOk then
    throwError "expected an explicit type for a collection of fields"
  let predicates ← IO.FS.readFile "../../core/tests/integration/source_forms/column_predicates.vive"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "finite predicates" predicates .logical)
  let methods ← IO.FS.readFile "../../core/tests/integration/source_forms/column_methods.vive"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "finite method predicates" methods .logical)
  let ordered ← IO.FS.readFile "../../core/tests/integration/source_forms/ordered_value.vive"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "ordered value" ordered .logical)
  let dimensions := "fn dimensions(x y:word) -> rows:u16, pixels:u32\n  h w := u16(y), u32(x)\n  return h, w"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "named results" dimensions .logical)
  let computed := "record Cell n:word derive copy forget
fn Cell_bump(edit c:Cell, delta:word)
  c.n += delta
fn score(limit:word=15, x:word,):word
  items:Cell[2] := [Cell(0),Cell(0)]
  items[0].bump(2)
  n := match x
    (1 | 4) =>
      if limit == 0 yield fail
      yield items[0].n +% limit
    _ => 9
  return n
pub fn caller():word => score(x:5) or return 0"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "computed arm" computed .logical)
  let arms := "fn f(x:word):word\n  return match x\n    0 => 9\n    _ => x"
  discard <| IO.ofExcept (Grammar.recognize grammar "program" "selected value" arms .logical)
  if (Grammar.recognize grammar "program" "missing value" (arms.replace "0 => 9" "0 =>") .logical).isOk then
    throwError "expected a value in the selected match arm"
  let rows := "fn f(mode:word):word\n  a b := match mode\n    static expand k in [3 5]\n      k => mode, k + 1\n    _ => 0, 1\n  return a + b"
  discard <| IO.ofExcept (Grammar.recognize grammar "program" "selected tuple" rows .logical)
  if (Grammar.recognize grammar "program" "empty arm group" (rows.replace "      k =>" "    k =>") .logical).isOk then
    throwError "expected indented arms for each expanded row"
  let imports := "pub import wire.steps (\n  Cell,\n  next as advance\n)"
  discard <| IO.ofExcept (Grammar.recognize grammar "program" "selections" imports .logical)
  if (Grammar.recognize grammar "program" "no continuation" (imports ++ ",\n  wire.keys (Key)") .logical).isOk then
    throwError "continued an import after a newline outside its parentheses"
  let suffix ← IO.FS.readFile "../../core/tests/integration/source_forms/declared_results.vive"
  for count in ["Shape::First.`mask`","Shape::{label}.{field}",
      "palette.Ink_{shade}.l{suffix}","palette.Ink_{shade}.`len`"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "dimension" "catalog size" count .mixed)
  let typed := "kind:word width flags:word=0"
  for fields in [typed, "kind:word, width flags:word=0", "kind:word, width:word=0, flags:word=1"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "result defaults" (suffix.replace typed fields) .logical)
  for fields in ["kind width flags:word=0", "kind:word, width:word=0, flags:word"] do
    if (Grammar.recognize grammar "logical-program" "result defaults" (suffix.replace typed fields) .logical).isOk then
      throwError "accepted ambiguous result defaults '{fields}'"
  for decl in ["pub dynamic Operation = Accumulate<word>", "variant Operation = Sum state:Total | Max state:Largest"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "dispatch" decl .logical)
  for source in ["on fail mutex_free(handle)", "invoke f(mode => edges) ?", "invoke f mode=>edges ?",
      "invoke f(input: mode => flags.edges, out: value)?", "permit[read@input] invoke f(input, 1 => status) ?"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "call" source .logical)
  for source in ["invoke f(mode =>) ?", "invoke f(mode, =>, edges) ?"] do
    if (Grammar.recognize grammar "logical-line" "call" source .logical).isOk then
      throwError "accepted an incomplete staged call argument '{source}'"

  let schema ← IO.ofExcept (Parser.Logical.schema grammar)
  for expr in ["[Left Right 7]", "[1 -2]", "catalog.Mode::*", "catalog.Mode::[Left Right]",
      "[1 + 2]", "[u8(255) +% 1, 7]"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-membership-set" expr expr .mixed)
  for expr in ["[1 +]", "[Left Right, 7]", "[Left Mode::Right]", "::[Left Right]", "::*", "Mode : : *"] do
    if (Grammar.recognize grammar "logical-membership-set" expr expr .mixed).isOk then
      throwError "accepted an incomplete or mixed-separator set '{expr}'"
  for expr in ["first<word,word>(x,y)", "x in [u8(255) +% 1, 7]", "x in y +% 1 .. z", "x in y..=z", "first<word,Item<word>>(x,y)", "x < y >> (z)",
      "limits.Second<u8,Sample<f32>>.inf.bits",
      "Row(1, ..recorded.header, offset: advance(edit state), 2)", "read(.., count: limit)", "Row(..0, count: width)",
      ".(.(..), 7)", "Tiny(.(n))", ".([3 5])", "[next(edit i), n]", "if ready then await job else rows[@offset]"] do
    discard <| IO.ofExcept (Parser.Logical.certify schema.down "expression" expr)

  for expr in ["n??", "f(x)?", "Tiny(n)?", "rows[..next(edit i)?]"] do
    if (Parser.Logical.certify schema.down "postfix" expr).isOk then
      throwError "accepted an ordinary expression with a stray postfix '{expr}'"

  for expr in ["xs[..]", "xs[..0]", "xs[i..]", "xs[i..n]", "rows[i].data[..next(edit i)]", "xs[0, n]"] do
    discard <| IO.ofExcept (Parser.Logical.certify schema.down "window" expr)
  for expr in ["xs[..,n]", "xs[..n,1]", "xs[i..n,1]", "xs[..n"] do
    if (Parser.Logical.certify schema.down "window" expr).isOk then
      throwError "accepted an incomplete or overlong window '{expr}'"
  for source in ["invoke use(edit rows[..n], src[..next(edit i)]) ?", "invoke use rows[i..n] ?"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "call window" source .logical)

  for source in ["a, b := ..7", "a, b, c = 1, ..-2", "return ..true, x", "if ok fail x, ..0"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "tuple" source .logical)

  for (rule, source) in [("logical-line", "using item := issue(n) or return 80"),
      ("logical-line", "x := step(n) or return 70"), ("value-arm", "0 => 6 / n or return 9")] do
    discard <| IO.ofExcept (Grammar.recognize grammar rule "inline refusal" source .logical)

  unless decide (Parser.Layout.Emission.Inline.Declared grammar) do
    throwError "the inline branch must contain an ordinary condition and a complete line"
  unless decide (Parser.Layout.Emission.Alternate.Declared grammar) do
    throwError "the inline alternative must introduce one logical line"
  for source in ["else xs[i].count +%= 1", "else invoke write(x) else refused"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-alternate" "alternate" source .logical)
  for source in ["if p then xs[i].count +%= 1", "else if p then xs[i] = f(x)",
      "if p then set xs[i](start: f(x), count)",
      "if p then y = if q then a else b", "if p then invoke write(x) else refused",
      "if p then guard x else refused", "if p then y = f(x) or return 1",
      "if p then invoke set x ?"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-inline" "branch" source .logical)
  for source in ["if p then", "if p then xs[] = 1", "if p then x +="] do
    if (Grammar.recognize grammar "logical-inline" "branch" source .logical).isOk then
      throwError "recognized an incomplete inline statement '{source}'"

  let start := "fn choose(p q:bool) -> x:word\n  x = 0\n  "
  discard <| IO.ofExcept (Vive.Source.parse (start ++ "if p then x = if q then 3 else 4"))
  for control in ["if p then while q", "if p then if q then x = 3"] do
    if (Vive.Source.parse (start ++ control)).isOk then
      throwError "accepted an incomplete branch '{control}'"

  unless decide (Parser.Layout.Emission.Update.Declared grammar) do
    throwError "the logical update shape and numeric operator table must match the parser"
  for statement in ["count++", "slots[i].count--", "peak .= max(current)"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "place update" (statement ++ "\n") .logical)
  let alias := "fn probe x:word -> out:word
  let total:word
  total = x
  static for n in [al]
    tot{n} +%= 1
  out = total"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "alias" alias .logical)
  let framed := "module keys\npub proc choose(x:word, r?:word) ok(=,r) err(=)\n  r = x"
  for source in ["module scope","import scope as `my-scope`",framed,"codes Tags\n  module fake\n" ++ framed] do
    discard <| IO.ofExcept (Grammar.recognize grammar "program" "named file" source .logical)
  for source in ["p.stamp += 1","xs[i].counter +%= 1"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "update" source .logical)
  for invalid in ["out === 1","xs[i] &&= true"] do
    if (Grammar.recognize grammar "logical-line" "update" invalid .logical).isOk then
      throwError "recognized an unsupported compound assignment '{invalid}'"


run_cmd
  let text ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let grammar := (← IO.ofExcept (Grammar.readEdition text)).rules
  logicalCases grammar
  checkTables grammar
  let family := "codes Palette
  Dark=7
fragment Write_dark(place dst, value)
  dst = value
fragment Select(place dst, syntax deliver, syntax group, syntax member)
  expand deliver(dst, {group}::{member})
family Probe()
  pub fn main() -> out:word
    expand Select(out, Write_dark, Palette, Dark)
instantiate Probe()"
  discard <| IO.ofExcept (Vive.Source.parse family)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "family" family .logical)
  for name in ["scratch","indexed_sort","view_fold","set","byte_translate","tests/collections/scratch"] do
    let path := s!"../../core/std/{name}.vive"
    discard <| IO.ofExcept (Grammar.recognize grammar "program" path (← IO.FS.readFile path))

  discard <| IO.ofExcept (Grammar.recognize grammar "frame-header" "qualified frame exits"
    "proc step(%lib.Counter.ready) -> %lib.Counter.ready ! %lib.Counter.empty" .mixed)
  discard <| IO.ofExcept (Grammar.recognize grammar "frame-header" "opened frame" "proc next(edit iter(..), item?) -> item" .mixed)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "branches" "match(c, Done, n, ->, selected, |, Missing, ->, absent)")

  let columns := "codes Event = First Last
codes Action c lookup action_id by label columns value:u16 label:bytes=.. flags:u8<Event.mask>=0
  Begin 40 flags: First
  End 12 label: done
fn cost() -> total:word
  first last := each [static for (member, value, label, flags) in Action => value]
  guard all [static for _ value _ _ in Action => any [first last] == value]
  total = first +% last
  return total"
  discard <| IO.ofExcept (Vive.Source.parse columns)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "columns" columns .logical)

  let labels := "codes Glyph columns text:bytes
  Mark \"Apply\"
static codes Actions columns label:bytes help:bytes empty:u8=`Glyph`::[]
  static suffix := \" patch\"
  FIX fix (`Glyph`::Mark.text suffix)"
  discard <| IO.ofExcept (Vive.Source.parse labels)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "projected byte groups" labels .logical)

  let costs := "static for name kind first in [costs u16 7]
  table {name} kind offsets starts u8
    first be\"\\x00\\x05\"
pub fn score():word => word(costs[0]) +% word(starts[1])"
  discard <| IO.ofExcept (Vive.Source.parse costs)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "generated numeric rows" costs .logical)

  let measures := "static table Measures
  a 3, (b, 7)
  a 3
fn score a b:word -> total:word
  total = 0
  static for value factor in Measures
    total +%= value *% factor"
  discard <| IO.ofExcept (Vive.Source.parse measures)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "shared literal rows" measures .logical)

  let sizes := "static for `tag` base in [Low 6, High 254]
  static top := base + 1
  domain Size_{tag} = 0..=top"
  discard <| IO.ofExcept (Vive.Source.parse sizes)
  discard <| IO.ofExcept (Grammar.recognize grammar "program" "local domains" sizes (.logical (some #[])))
  let escaped := sizes ++ "\ndomain Last = 0..=top"
  if (Grammar.recognize grammar "program" "outer domain" escaped (.logical (some #[]))).isOk then
    throwError "a static local remained bound after dedent"

  let layout := "frame Line-item unit-price:word\n  expose unit-price\n  state in-stock unit-price"
  discard <| IO.ofExcept (Grammar.recognize grammar "named-frame" "physical names" layout .logical)
  if (Grammar.recognize grammar "named-frame" "split slot" (layout.replace "unit-price" "unit -price") .logical).isOk then
    throwError "a physical slot crossed a word boundary"

  let names := "static table Labels
  left 3
  right 5
static codes Item
  static for stem _ in Labels
    {stem}_small
fn last() -> result:word => Item::right_small"
  discard <| IO.ofExcept (Vive.Source.parse names)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "generated catalog names" names .logical)

  let factors := "static table `field-factors` =
  static for key coefficient in [left 3, right 5]
    (key, coefficient)"
  discard <| IO.ofExcept (Grammar.recognize grammar "literal-table" "generated tuples" factors .logical)
  if (Grammar.recognize grammar "literal-table" "literal cells" (factors.replace " =" "") .logical).isOk then
    throwError "accepted nested row generation without ="

  let continued := "fn probe() -> out:word
  static for (x, y) in [(2,3)
                        , (5,
                           7)]
    static if x < y
      out = x + y
    static else
      out = x"
  discard <| IO.ofExcept (Vive.Source.parse continued)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "continued" continued .logical)

  discard <| IO.ofExcept (Grammar.recognize grammar "static-header" "column bounds"
    "static for i in Span::First.true..=Span::`Last`.`true`" .mixed)
  for header in ["for i in ..limit", "for i in start..limit", "for i, v in rows over ..limit",
                 "for i, x place y in left[start..stop] edit right[first,count]"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-control" "range" (header ++ "\n  next = i") .logical)

  let terms ← IO.ofExcept (Grammar.read "program = term | \"pair\", term, term; term = \">\" | IDENT, [ \"<\", term, \">\" ];")
  discard <| IO.ofExcept (Grammar.recognize terms "program" "nested" "A<B<C>>" .mixed)
  if (Grammar.recognize terms "program" "operators" "pair >>" .mixed).isOk then
    throwError "split a shift into two standalone operators"
