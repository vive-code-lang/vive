-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module.Reader
import ViveProofs.Grammar.Edition
import ViveProofs.Parser.Declarations.Source
import ViveProofs.Grammar.Modules
import ViveProofs.Parser.Logical.Certificate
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

run_cmd
  let text ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let grammar := (← IO.ofExcept (Grammar.readEdition text)).rules
  discard <| IO.ofExcept (Parser.Declarations.checkProgramRules grammar)
  let cases ← grammarCases
  for path in cases do
    discard <| IO.ofExcept (Grammar.recognize grammar "program" path.toString (← IO.FS.readFile path))
  IO.println s!"Checked Surface syntax for {cases.size} sources using {grammar.length} EBNF productions."

  let capture := "extern c noescape fn walk(src:bytes, edit dst:mutbytes) = scan via visit"
  for (rule,profile,end_) in [("logical-provider",Grammar.Profile.logical,"\n"), ("braced-provider",.mixed,";")] do
    let parse := fun args => Grammar.recognize grammar rule "callback" (capture ++ args ++ end_) profile
    discard <| IO.ofExcept (parse "(src, dst)")
    for bad in ["()", "(src,)", "(src, dst]"] do
      if (parse bad).isOk then throwError "expected complete, nonempty callback captures"
  for (rule, profile, decl) in [("logical-type-decl", Grammar.Profile.logical, "struct Window bounds(*):Span\n"),
                                 ("braced-type", .mixed, "struct Window { bounds(*):Span; }")] do
    let parse := fun keys => Grammar.recognize grammar rule "child fields" (decl.replace "*" keys) profile
    discard <| IO.ofExcept (parse "*")
    for bad in ["* first", "first *", ""] do
      if (parse bad).isOk then throwError "expected a lone * or a nonempty list of field names"
  for decl in ["record Pixel ..Channels:u8", "record Pixel\n  read order ..Image.Channels:u8 tag:u32"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-type-decl" "field group" decl .logical)
  if (Grammar.recognize grammar "logical-type-decl" "missing group type" "struct Pixel ..Channels" .logical).isOk then
    throwError "expected an explicit type for a collection of fields"
  let predicates ← IO.FS.readFile "../../core/tests/integration/source_forms/column_predicates.vive"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "finite predicates" predicates .logical)
  let methods ← IO.FS.readFile "../../core/tests/integration/source_forms/column_methods.vive"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "finite method predicates" methods .logical)
  let ordered ← IO.FS.readFile "../../core/tests/integration/source_forms/ordered_value.vive"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "ordered value" ordered .logical)
  for (rule, profile, end_) in [("logical-line", Grammar.Profile.logical, "\n"), ("logical-statement", .mixed, ";")] do
    let parse := fun row => Grammar.recognize grammar rule "conditional result" (row ++ end_) profile
    discard <| IO.ofExcept (parse "ready(x)? => x, y")
    for bad in ["ready(x)? =>", "=> x, y"] do
      if (parse bad).isOk then throwError "expected a condition and a result"
  let tail := "h, w\n"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "final tuple" tail .logical)
  let dimensions := "fn dimensions(x y:word) -> rows:u16, pixels:u32\n  h w := u16(y), u32(x)\n  " ++ tail
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "named results" dimensions .logical)
  let suffix ← IO.FS.readFile "../../core/tests/integration/source_forms/declared_results.vive"
  let typed := "kind:word width flags:word=0"
  for fields in [typed, "kind:word, width flags:word=0", "kind:word, width:word=0, flags:word=1"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "result defaults" (suffix.replace typed fields) .logical)
  for fields in ["kind width flags:word=0", "kind:word, width:word=0, flags:word"] do
    if (Grammar.recognize grammar "logical-program" "result defaults" (suffix.replace typed fields) .logical).isOk then
      throwError "accepted ambiguous result defaults '{fields}'"
  for decl in ["pub dynamic Operation = Accumulate<word>", "variant Operation = Sum state:Total | Max state:Largest"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "dispatch" decl .logical)
  for source in ["invoke f(mode, =>, edges) ?", "permit[read@input] f(input, 1, =>, status) ?"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "call" source .logical)
  for source in ["invoke f(mode, =>) ?", "invoke f(mode => edges) ?"] do
    if (Grammar.recognize grammar "logical-line" "call" source .logical).isOk then
      throwError "accepted an incomplete staged call argument '{source}'"

  let schema ← IO.ofExcept (Parser.Logical.schema grammar)
  for expr in ["[Left Right 7]", "[1 -2]", "::[Left Right]", "Mode::[Left Right]"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-membership-set" expr expr .value)
  for expr in ["[1 + 2]", "[Left Right, 7]", "[Left Mode::Right]"] do
    if (Grammar.recognize grammar "logical-membership-set" expr expr .value).isOk then
      throwError "accepted a compound or mixed-separator set '{expr}'"
  for expr in ["first<word,word>(x,y)", "x in y +% 1 .. z", "x in y..=z", "first<word,ref<word>>(x,y)", "x < y >> (z)",
      "Row(1, ..recorded.header, offset: advance(edit state)?, 2)", "read(.., count: limit)?", "Row(..0, count: width)",
      ".(.(..), 7)?", ".([3 5])", "[next(edit i)?, n]?"] do
    discard <| IO.ofExcept (Parser.Logical.certify schema.down "expression" expr)

  for expr in ["xs[..]", "xs[..0]", "xs[i..]", "xs[i..n]", "rows[i].data[..next(edit i)?]", "xs[0, n]"] do
    discard <| IO.ofExcept (Parser.Logical.certify schema.down "window" expr)
  for expr in ["xs[..,n]", "xs[..n,1]", "xs[i..n,1]", "xs[..n"] do
    if (Parser.Logical.certify schema.down "window" expr).isOk then
      throwError "accepted an incomplete or overlong window '{expr}'"
  for source in ["invoke use(edit rows[..n], src[..next(edit i)?]) ?", "invoke use rows[i..n] ?"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "call window" source .logical)

  for source in ["a, b := ..7", "a, b, c = 1, ..-2", "return ..true, x", "if ok fail x, ..0"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "tuple" source .logical)

  unless decide (Parser.Layout.Emission.Inline.Declared grammar) do
    throwError "the inline branch must contain an ordinary condition and a complete line"
  unless decide (Parser.Layout.Emission.Alternate.Declared grammar) do
    throwError "the inline alternative must introduce one logical line"
  for source in ["else xs[i].count +%= 1", "else invoke write(x) else refused"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-alternate" "alternate" source .logical)
  for source in ["if p then xs[i].count +%= 1", "else if p then xs[i] = f(x)?",
      "if p then set xs[i](start: f(x)?, count)",
      "if p then y = if q then a else b", "if p then invoke write(x) else refused",
      "if p then guard x else refused", "if p then y = f(x)? or return 1",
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
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-statement" "place update" (statement ++ ";") .mixed)
  let alias := "private probe x:word -> out:word
  let total:word
  total = x
  static for n in [al]
    tot{n} +%= 1
  out = total"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "alias" alias .logical)
  let framed := "frame module keys; private choose(value:word) -> result:word = value;"
  discard <| IO.ofExcept (Grammar.recognize grammar "frame-module" "private name" framed .mixed)
  for source in ["p.stamp += 1","xs[i].counter +%= 1"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-line" "update" source .logical)
  for invalid in ["out === 1","xs[i] &&= true"] do
    if (Grammar.recognize grammar "logical-line" "update" invalid .logical).isOk then
      throwError "recognized an unsupported compound assignment '{invalid}'"

  let indexed := "codes Cell = Low High\nfn peak(src:bytes) -> out:word\n  return max(src.u8[Cell::Low] src.u8[Cell::High])"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "indexed operands" indexed .logical)
  discard <| IO.ofExcept (Vive.Source.parse indexed)
  let forms ← IO.ofExcept (Parser.Family.Form.staticSchema grammar)
  let table := #["static for (x, y) in [", "  (2,", "  3), (5, 7),", "]"]
  discard <| IO.ofExcept (Parser.Family.Form.checkTable forms.down "pairs" table 0 (by decide))
  let plain := #["static for x y in [", "  a 3, b 7,", "]"]
  discard <| IO.ofExcept (Parser.Family.Form.checkTable forms.down "grouped pairs" plain 0 (by decide))
  for header in ["static for i in ..3", "static for pos, i in 2..5",
                 "static for n in [Span::Last.stop Span::First.mask]",
                 "static for i in Span::First..Span::Last.limit", "static for i in (skip + 1)..Color.len",
                 "static for i in ..(if n then n - 1 else 0)"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "static-header" "row selectors" header .mixed)
  let family := "codes Palette =
  Dark=7
fragment Write_dark(value)
  out = value
fragment Select(op, group, member)
  expand Write_{op}({group}::{member})
family Probe()
  fn probe() -> out:word
    expand Select(dark, Palette, Dark)
instantiate Probe()"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "family" family .logical)

  let columns := "codes Event = First Last
codes Action c lookup action_id by label columns value:u16 label:bytes=.. flags:u8<Event.mask>=0
  Begin 40 flags: First
  End 12 label: done
fn cost() -> total:word
  total = 0
  static for (member, value, label, flags) in Action
    total +%= value
  return total"
  discard <| IO.ofExcept (Vive.Source.parse columns)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "columns" columns .logical)

  let labels := "fragment Labels suffix=\" patch\"
  FIX fix (\"Apply\" suffix)
static codes Actions columns label:bytes help:bytes
  expand Labels"
  discard <| IO.ofExcept (Vive.Source.parse labels)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "projected byte groups" labels .logical)

  let measures := "static table Measures
  a 3, (b, 7)
  a 3
fn score a b:word -> total:word
  total = 0
  static for value factor in Measures
    total +%= value *% factor"
  discard <| IO.ofExcept (Vive.Source.parse measures)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "shared literal rows" measures .logical)

  let rules := "static table Rules
  < +% 1
  == *% 2

fn score n:word -> points:word
  points = 5
  static for {test} update amount in Rules
    if 4 {test} n
      points update= amount
  return points"
  discard <| IO.ofExcept (Vive.Source.parse rules)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "operator rows" rules .logical)

  let supplied := "fragment Items
  ..body
static table Labels =
  expand Items
    left 3
    right 5
static codes Item =
  static for stem _ in Labels
    expand Items
      {stem}_small
fn last() -> result:word = Item::right_small"
  discard <| IO.ofExcept (Vive.Source.parse supplied)
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "supplied catalog rows" supplied .logical)

  let factors := "static table Factors =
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

  for header in ["for i in ..limit", "for i in start..limit", "for i, v in rows over ..limit"] do
    discard <| IO.ofExcept (Grammar.recognize grammar "logical-control" "range" (header ++ "\n  next = i") .logical)

  let terms ← IO.ofExcept (Grammar.read "program = term | \"pair\", term, term; term = \">\" | IDENT, [ \"<\", term, \">\" ];")
  discard <| IO.ofExcept (Grammar.recognize terms "program" "nested" "A<B<C>>" .mixed)
  if (Grammar.recognize terms "program" "operators" "pair >>" .mixed).isOk then
    throwError "split a shift into two standalone operators"
