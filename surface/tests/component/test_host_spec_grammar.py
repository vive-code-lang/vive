"""Read complete Surface programs through the published EBNF."""
from pathlib import Path
import unittest

from scripts.spec_grammar import Grammar

ROOT = Path(__file__).resolve().parents[3]


class HostSpecGrammar(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.grammar = Grammar((ROOT/'surface/spec/grammar.ebnf').read_text())

    def test_private_ambient_formulas_and_packed_store(self):
        self.grammar.accepts("""ambient fn scalar = f32.expr x0 + x1
ambient fn strict = f64.call_expr sqrt(x0 + bits((0)))
ambient fn stable = f64.region_expr ordered x0*x0
ambient fn phase = f64.native_expr [sin(x0), cos(x0)]
ambient fn widen = f32.from_f16_bits
fn store(dst:mutbytes, big:word)
  dst.u32(big)[0] = 1
""")
        for text in ("ambient fn pair = f32.call_expr [x0,x1]", "fn store(dst:mutbytes)\n  dst.u32()[0] = 1"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.grammar.accepts(text)

    def test_logical_else_if_tuple_arms_and_template_binding(self):
        self.grammar.accepts("""places: word
static for op in [first, second]
  extern c fn leaf_{op}(x) -> y = vive_{op}
fn classify tag -> y
  if tag == 1
    return 2
  else if tag == 2
    return 3
  else
    return 4
fn pair tag -> left right
  match tag
    1 => return 1, 2
    _ => return 3, 4
""")

    def test_nominal_fields_and_substituted_precision_and_effect(self):
        self.grammar.accepts("""static for p in [f32,f64]
  ambient fn twice_{p} = p.native_expr x0 + x0
record Cursor order read key:word
record Group order left order right:word
record Mark order order:word
opaque record Pos anchored bytes offset:word
opaque record PairPos paired left right left:Pos right:Pos
fn combine(a b:bytes, take x:Pos@a, take y:Pos@b):PairPos@a&b
  return PairPos(move x, move y)
resource Frame read owner:word
pub sealed variant Choice = Empty | Present value:word derive copy forget
places: word
static for op in [exchange, fetch_add]
  extern c threadsafe fn {op}_raw id operand -> old ! old = vv_atomic_{op} nowait atomic.{op}@id
""")
        for text in ("record Cursor order order key:word", "ambient fn twice = p.native_expr x0 + x0"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.grammar.accepts(text)

    def test_indented_closure_and_shifted_call_operand(self):
        self.grammar.accepts("""places: word
fn consume(x)
  return
fn convert(x) -> y
  get := fn() -> out:word
    return x
  consume x>>1
  return get()
""")

    def test_inclusive_static_range_supplies_record_fields(self):
        self.grammar.accepts("""static table Channels =
  static for i in 1..=3
    axis_{i}
record Point ..Channels:u8
fn point():Point => .(static for i in 1
  ..=3 => i)
""")

    def test_multiline_tables_with_multiple_and_indexed_binders(self):
        self.grammar.accepts("""static for (name,
  amount) in [
  (small, 1),
  (same, 0),
]
  fn {name}() -> y:word
    y = amount
    static expand i, field factor in [
      lo 2,
      hi 4,
    ]
      y +%= factor
    return y
""")

    def test_generated_numeric_columns(self):
        self.grammar.accepts("""family Samples name field width kind value
  table {name}
    columns {field} back:f{width} item:{kind}
    -value 1/{value} 0
instantiate Samples Rates gain 32 u8 2
""")
        for text in ("table costs kind\n  7\n", "table costs u16\n  first\n",
                     "table costs\n  columns item:u8<Event>\n  4\n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.grammar.accepts(text)

    def test_selected_imports_and_re_exports(self):
        self.grammar.accepts('import "steps.vive" as ops (advance), std.result (Result)')
        self.grammar.accepts('pub import lib.steps (Cell as Item, next), "keys.vive" (Key)')
        self.grammar.accepts('pub import lib.steps (\n  Cell as Item,\n  next\n)\nfn use(x:Item):Item => x')
        with self.assertRaises(ValueError):
            self.grammar.accepts('pub import lib.steps (Cell),\n  lib.keys (Key)')
        for path in ("lib.steps (*)", "lib.steps", "lib.steps as ops"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.grammar.accepts("pub import " + path)

    def test_long_sequence_of_declarations(self):
        declarations = "".join(f"domain T{i} = 0..=1\n" for i in range(1500))
        self.grammar.accepts(declarations + "pub fn f(x:T1499):T1499 => x")

    def test_unknown_production_inside_a_group(self):
        with self.assertRaisesRegex(ValueError, r"rules\.ebnf:2:3: .*missing"):
            Grammar('program = "module", {\n  missing, INT\n};', "rules.ebnf")

    def test_embedded_location_after_indentation_and_shift(self):
        text = "places: word\nfn convert(x) -> y\n  return x >> )"
        with self.assertRaisesRegex(ValueError, r"SPEC\.md:42:15:"):
            self.grammar.check_example(text, "SPEC.md", first_line=40)

    def test_fragment_transfers_and_variant_bindings(self):
        program = """places: word
variant Choice = Left x:word | Right
fragment Scan()
  for i in 0..n
    if i == 1 break
fn pick(take choice:Choice,n:word) -> out:word
  expand Scan()
  match choice
    Left(x) => return x
    Right => return 0
"""
        self.grammar.accepts(program)
        self.grammar.accepts(program.replace("fragment Scan()", "fragment Scan() local i"))
        with self.assertRaises(ValueError):
            self.grammar.accepts(program.replace("fragment Scan()", "fragment Scan() local .."))

    def test_earlier_clients_still_parse(self):
        for path in sorted((ROOT / 'core/tests/integration/compatibility/1.0').glob('*.vive')):
            with self.subTest(file=path.name):
                self.grammar.check_example(path.read_text(), path)

    def test_table_words_keep_their_own_quoted_and_hexadecimal_spellings(self):
        self.grammar.accepts('table magic u16 offsets cut u8\n  be"\\xffA" 0X00FF 0b10_01 1_0 0x1_F\n')
        for cell in ('be "AB"', 'be"\\u{41}"', '0b_10', '1__0', '0X1_F', '18446744073709551616'):
            with self.subTest(cell=cell), self.assertRaises(ValueError):
                self.grammar.accepts('table magic u16\n  ' + cell + '\n')
        for value in ('be"AB"', '0XFF'):
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.grammar.accepts('fn value():word => ' + value + '\n')

    def test_host_stays_contextual(self):
        self.grammar.accepts("""module names
import lib.types as host
pub fn run(x:host.N):host.Reply => host.choose(x)
""")
        self.grammar.accepts("domain host = 0..=9\npub fn run(x:host):host => x")

    def test_escaped_backtick_stays_inside_one_symbol(self):
        self.grammar.accepts("pub proc `a\\`b`() ok() err()\n  return ok")

    def test_text_and_byte_escapes(self):
        source = 'pub fn run():word => consume({})\n'
        for token in (r'"café\0\\u{d800}"', r'"\u{1f309}"', r'b"\xff"'):
            self.grammar.accepts(source.format(token))
        for token in (r'"\xff"', r'"\u{d800}"', r'b"\u{41}"', r'b"\x1"'):
            with self.subTest(token=token), self.assertRaises(ValueError):
                self.grammar.accepts(source.format(token))

    def test_tabs_are_not_indentation(self):
        self.grammar.accepts("pub fn run():word\n\t# hidden\n  /*\n\t*/ return\t7")
        for margin in ("\t", " \t ", "\t  "):
            with self.subTest(margin=margin), self.assertRaisesRegex(ValueError, "spaces, not tabs"):
                self.grammar.accepts(f"pub fn run():word\n{margin}return 7")

    def test_names_in_nested_expressions(self):
        self.grammar.accepts("""fn pass(x:word) -> out:word => x
pub fn run(view:word, sum:word) -> out:word
  return pass(pass(if view > 0 then sum else view))
""")

    def test_statement_and_value_arms(self):
        self.grammar.accepts("""pub fn classify(k:word):word
  x := match k
    0 => 3
    _ =>
      yield k + 1
  match x
    3 => return 5
    _ => return x
""")
        for arm in ("3 => 5", "3 =>", "3 => { return 5; }"):
            with self.subTest(arm=arm), self.assertRaises(ValueError):
                self.grammar.accepts(f"fn f(x:word):word\n  match x\n    {arm}")

    def test_identifier_reservations_follow_the_declaration_kind(self):
        for name in ("as", "move", "sum", "then", "_"):
            with self.subTest(name=name):
                self.grammar.accepts(f"domain {name} = 0..=9")
        for name in ("view", "record"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.grammar.accepts(f"domain {name} = 0..=9")

    def test_complete_qualified_headers(self):
        header = "pub fn decode(tag:wire.Tag) -> main:word extra:i16=-2 bits:word=0b10"
        self.grammar.accepts(header + "\n  return 1, -2, 0b10")
        self.grammar.accepts("family Decode\n  " + header + " = core")
        for text in ["fn mask(x:word):word = x", "pub fn mask(x:word) =>",
                     "pub fn mask(x:word):word { return x; }", "module symbols;"]:
            with self.subTest(source=text), self.assertRaises(ValueError):
                self.grammar.accepts(text)


if __name__ == '__main__':
    unittest.main()
