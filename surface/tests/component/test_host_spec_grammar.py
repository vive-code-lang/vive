"""Canonical grammar covers host spelling without claiming type admission."""
import json
from pathlib import Path
import unittest

from scripts.spec_grammar import Grammar

ROOT = Path(__file__).resolve().parents[3]
PLAN = json.loads((ROOT/'surface/tests/host-ordering/source-plan.json').read_text())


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
    1 => 1, 2
    _ => 3, 4
""")

    def test_nominal_fields_and_substituted_precision_and_effect(self):
        self.grammar.accepts("""static for p in [f32,f64]
  ambient fn twice_{p} = p.native_expr x0 + x0
record Cursor order read key:word
record Group order left order right:word
record Mark order order:word
private record Pos anchored bytes offset:word
private record PairPos paired left right left:Pos right:Pos
fn combine(a b:bytes, take x:Pos@a, take y:Pos@b) -> PairPos@a&b
  return PairPos(move x, move y)
resource Frame read owner:word
sealed variant Choice = Empty | Present value:word derive copy forget
places: word
static for op in [exchange, fetch_add]
  extern c threadsafe fn {op}_raw id operand -> old ! old = vv_atomic_{op} nowait atomic.{op}@id
""")
        self.grammar.accepts("frame module demo; record Cursor { read order key: word; }")
        for text in ("record Cursor order order key:word", "ambient fn twice = p.native_expr x0 + x0"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.grammar.accepts(text)

    def test_indented_closure_and_shifted_call_operand(self):
        self.grammar.accepts("""places: word
fn consume(x)
  return
fn convert(x) -> y
  let get = fn() -> out:word
    return x
  consume x>>1 ?
  return get()?
""")

    def test_inclusive_static_range_supplies_record_fields(self):
        self.grammar.accepts("""static table Channels =
  static for i in 1..=3
    axis_{i}
record Point ..Channels:u8
""")

    def test_multiline_tables_with_multiple_and_indexed_binders(self):
        self.grammar.accepts("""static for name amount in [
  small 1,
  same 0,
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
        declarations = "".join(f"domain T{i} = 0..1;\n" for i in range(1500))
        self.grammar.accepts("module many;\n" + declarations + "pub f(x:T1499)->T1499 { return x; }")

    def test_unknown_production_inside_a_group(self):
        with self.assertRaisesRegex(ValueError, r"rules\.ebnf:2:3: .*missing"):
            Grammar('program = "module", {\n  missing, INT\n};', "rules.ebnf")

    def test_embedded_location_after_indentation_and_shift(self):
        text = "places: word\nfn convert(x) -> y\n  return x >> )"
        with self.assertRaisesRegex(ValueError, r"SPEC\.md:42:15:"):
            self.grammar.check_example(text, "SPEC.md", first_line=40)

    def test_fragment_transfers_and_variant_bindings(self):
        self.grammar.accepts("""places: word
variant Choice = Left x:word | Right
fragment Scan()
  for i in 0..n
    if i == 1 break
fn pick(take choice:Choice,n:word) -> out:word
  expand Scan()
  match choice
    Left(x) => x
    Right => 0
""")

    def test_canonical_grammar_covers_every_admitted_frozen_source_file(self):
        for case in PLAN['cases']:
            if case['candidate']['status'] != 'checked': continue
            for name, text in case['files'].items():
                with self.subTest(case=case['id'], file=name):
                    self.assertGreater(self.grammar.accepts(text)['tokens'], 0)

    def test_host_remains_contextual_for_domains_functions_and_import_qualifiers(self):
        self.assertNotIn('host', self.grammar.keywords)
        for source in [
            'module names; pub domain host=0..9; pub run(x:host)->host { return x; }',
            'module names; domain N=0..9; host(x:N)->N { return x; }',
            'module names; import lib.types as host; pub run(x:host.N)->host.Reply { return host.choose(x); }',
        ]:
            with self.subTest(source=source): self.grammar.accepts(source)

    def test_identifier_reservations_follow_the_declaration_kind(self):
        for name in ('as', 'move', 'sum', 'then', '_'):
            with self.subTest(name=name):
                self.grammar.accepts(f'module names; domain {name} = 0..9;')
        for name in ('view', 'record'):
            with self.subTest(name=name):
                with self.assertRaises(ValueError):
                    self.grammar.accepts(f'module names; domain {name} = 0..9;')

    def test_escaped_backtick_stays_inside_one_symbol(self):
        self.grammar.accepts(r'frame module symbols; proc `a\`b`() ok() err() {}')

    def test_text_and_byte_escapes(self):
        source = 'pub fn run():word => consume({})?\n'
        for token in (r'"café\0\\u{d800}"', r'"\u{1f309}"', r'b"\xff"'):
            self.grammar.accepts(source.format(token))
        for token in (r'"\xff"', r'"\u{d800}"', r'b"\u{41}"', r'b"\x1"'):
            with self.subTest(token=token), self.assertRaises(ValueError):
                self.grammar.accepts(source.format(token))

    def test_physical_names_in_nested_expressions(self):
        self.grammar.accepts('''module names;
            fn pass(x:word) -> out:word { return x; }
            fn run(view:word, sum:word) -> out:word {
                return pass(pass(if view then sum else view)?)?;
            }
        ''')

    def test_syntax_probe_does_not_conflate_host_types_with_admitted_lifetimes(self):
        for identity in ('return-host-root', 'host-payload-in-named-outcome', 'host-payload-in-general-variant'):
            case = next(row for row in PLAN['cases'] if row['id'] == identity)
            self.assertEqual(case['candidate']['status'], 'rejected')
            for text in case['files'].values(): self.grammar.accepts(text)

    def test_host_references_are_monomorphic_and_do_not_declare_source_schemas(self):
        for text in [
            'module names; pub run(view input:host Order[Bool])->Bool { return true; }',
            'module names; pub run(view input:host Order<Bool>)->Bool { return true; }',
            'module names; host Order value:Bool; pub run()->Bool { return true; }',
        ]:
            with self.subTest(source=text), self.assertRaises(ValueError): self.grammar.accepts(text)


if __name__ == '__main__':
    unittest.main()
