"""Record fields, variant cases and helpers keep their lexical meanings."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, request
from surface.tools import context


HERE = Path(__file__).resolve().parents[1] / 'modules/lexical'


def report(source, inputs, **options):
    return request("run", path="client.vive", source=source, entry="report",
                   inputs=inputs, **options)["observation"]["result"]


class ModuleLexical(unittest.TestCase):
    def test_data_templates_distinguish_fields_from_schema_clauses(self):
        source = """family Shapes(`columns`, `derive`, Ty, initial)
  table Rates
    columns {columns}:Ty
    initial
  pub record Item {derive}:Ty
    derive copy forget
instantiate Shapes(fee, amount, u16, 7)
pub fn report():word
  r := Item(u16(Rates::fee[0]))
  return word(r.amount)
"""
        self.assertEqual(report(source, []), 7)
        for clause, declaration in [
            ('columns', 'table Rates\n    {key} fee:u16\n    7'),
            ('derive', 'record Item amount:u16 {key} copy forget'),
        ]:
            bad = f'family Make(key)\n  {declaration}\ninstantiate Make({clause})'
            with self.subTest(clause=clause), self.assertRaises(Diagnostic):
                request('check', path='client.vive', source=bad)

    def test_compound_worker_markers_keep_their_operand_names(self):
        source = """import std.channel
family Make(`spawn`, recv)
  pub fn report():bool !{spawn} => !{spawn}
  pub proc poll in out?:word @rx ok out err - !{spawn}
    channel.try-recv recv -> ready waiting
  ready:
    channel.close-rx
    return ok
  waiting:
    channel.close-rx
    return err
  end
instantiate Make(true, out)
"""
        self.assertIs(report(source, []), False)

    def test_generated_slots_and_labels_keep_the_physical_control_flow(self):
        source = """family Make(Name, ok, Label)
  pub proc Name in x:word ok?:word ok = ok err =
    lt x 100 else bad_{Label}
    dup ok x
    return ok
  bad_{Label}: return err
  end
instantiate Make(readOne, out, refused)
pub fn report(x:word):word => readOne(x)
"""
        self.assertEqual(report(source, [97]), 97)
        refused = request('run', path='client.vive', source=source, entry='report', inputs=[100])
        self.assertEqual(refused['observation']['status'], 'err')
        for slot, op, value in [('arg', 'set', 'out?:word'), ('out?:word', 'arg', 'set')]:
            bad = f"""family Build(arg)
  pub proc run in {slot} ok out err -
    {op} out 7
    return ok
  end
instantiate Build({value})
"""
            with self.subTest(value=value), self.assertRaises(Diagnostic):
                request('check', path='client.vive', source=bad)

    def test_generated_header_inputs_fill_types_signatures_and_defaults(self):
        source = """signature Args(x:word)
family Make(Name, Inputs, T, initial)
  pub fn Name(..Inputs, extra:T=initial):word => x +% extra
instantiate Make(readOne, Args, word, 2)
pub fn report():word => readOne(5)
"""
        self.assertEqual(report(source, []), 7)
        for bad in (source.replace('..Inputs', 'Inputs').replace('readOne, Args,', 'readOne, ..Args,'),
                    source.replace('extra:T=initial', 'extra:T').replace('Args, word, 2', 'Args, word=2, 2')):
            with self.subTest(source=bad), self.assertRaises(Diagnostic):
                request('check', path='client.vive', source=bad)

    def test_a_name_can_be_generated_after_a_literal_declaration_keyword(self):
        source = """family Make(Suffix, Name)
  pub fn Name():word => 7
instantiate Make(n, readOne)
pub fn report():word => readOne()
"""
        self.assertEqual(report(source, []), 7)
        with self.assertRaises(Diagnostic):
            request('check', path='client.vive', source=source.replace('pub fn Name', 'pub f{Suffix} Name'))

    def test_escaped_columns_preserve_worker_keywords(self):
        source = """static for (`fn`, `move`, `val`) in [(1, 2, 3)]
  pub fn report():word
    step := move fn(val `fn`:u8):word => word(`fn` +% 1)
    return `fn` * 100 + `move` * 10 + `val` + step(255)
"""
        self.assertEqual(report(source, []), 123)

    def test_nested_row_selectors_keep_their_kind_and_origin(self):
        provider = """record Point x y:word derive copy forget
codes Point = A B C
pub fragment Tally(place n, syntax extra)
  static for source in [Point(..) Point extra]
    n *%= 10
    static for item in source
      n +%= 1
"""
        client = """import lib (Tally)
record Point a b c d:word derive copy forget
pub fn report():word
  n := 0
  expand Tally(n, Point(..))
  return n
"""
        self.assertEqual(report(client, [], files={"lib.vive": provider}), 234)

    def test_field_procedure_and_local_can_share_a_name(self):
        source = """domain N = 0..=10
record Counts sum:N derive copy forget
variant Change = Keep | Add amount:N derive copy forget
fn sum(row:Counts, val delta:Change):N
  match delta
    Keep => return row.sum
    Add(x) => return row.sum + x
pub fn report(n:N):N
  sum := sum(Counts(4), Change.Add(n))
  return sum
"""
        self.assertEqual(report(source, [3]), 7)

    def test_unpack_a_nested_record_with_a_field_named_sum(self):
        source = """record Count value:word
record Stats sum:Count
pub fn report(n:word) -> result:word
  row := Stats(Count(n))
  unpack row item
  unpack item result
"""
        self.assertEqual(report(source, [9]), 9)

    def test_construct_records_with_builtin_fields(self):
        source = """pub record Count value:word active:bool derive copy forget
pub fn make(n:u8):Count => Count(word(n), n > 0)
pub fn report(n:u8):word
  count := make(n)
  if count.active return count.value
  return 1
"""
        for n, expected in ((9, 9), (0, 1)):
            self.assertEqual(report(source, [n]), expected)

    def test_grouped_fields_keep_distinct_positions(self):
        source = """pub record Edge lo hi:u8 active:bool derive copy forget
pub fn width(e:Edge):i16
  if e.active return i16(e.hi) - i16(e.lo)
  return 0
pub fn report(x y:u8):i16 => width(Edge(x, y, true))
"""
        for fields in ('lo hi:u8', 'lo:u8 hi:u8'):
            self.assertEqual(report(source.replace('lo hi:u8', fields), [255, 1]), -254)
        for fields in ('hi hi:u8', 'lo hi:u8 mid hi:u8'):
            with self.assertRaises(Diagnostic) as caught:
                request('check', path='client.vive', source=f'pub record Edge {fields} active:bool')
            self.assertEqual(caught.exception.token.line, 1)
            self.assertIn("duplicate record field 'hi'", caught.exception.message)

    def test_imported_field_selectors_honor_each_peer(self):
        files = {
            "firm.vive": """pub opaque record A open in west.vive low high:word
pub opaque record B open in east.vive high low:word
""",
            "relay.vive": "import firm as f\npub type A = f.A\npub type B = f.B",
        }
        source = """import west (rank_high)
import east (rank_low)
pub fn report():word => rank_high() + 10 * rank_low()
"""
        for provider in ("firm", "relay"):
            for client, row in (("west", "A"), ("east", "B")):
                files[f"{client}.vive"] = f"""import {provider} ({row} as Item)
static for field i in Item(..)
  pub fn rank_{{field}}():word => i
"""
            self.assertEqual(report(source, [], files=files), 11)

    def test_nested_record_and_variant_payloads_select_imported_fields(self):
        base = 'pub record Num n:u8 derive copy forget\n'
        cases = [
            ("""pub domain N = 0..=7
pub record Box num:Num mark:N derive copy forget
pub fn peek(b:Box):u8 => b.num.n""", 't.Box(t.Num(n), 0)'),
            ("""pub variant Choice = Empty | Selected x:Num derive copy forget
pub fn peek(val c:Choice):u8
  match c
    Empty => return 0
    Selected(x) => return x.n""", 't.Choice.Selected(t.Num(n))'),
        ]
        for declarations, argument in cases:
            source = f'import types as t\npub fn report(n:u8):u8 => t.peek({argument})'
            self.assertEqual(report(source, [255], files={'types.vive': base + declarations}), 255)

    def test_copyable_and_consumed_records_in_the_same_module(self):
        path = HERE.parents[2] / 'spec/examples/mixed-records.vive'
        sample = {'point': {'x': 255, 'y': 1}, 'valid': True}
        toggled = request('run', path=path, entry='toggle', inputs=[sample])
        self.assertEqual(toggled['observation']['result'], dict(sample, valid=False))
        count = request('run', path=path, entry='count', inputs=[513])
        self.assertEqual(count['observation']['result'], 513)

    def test_nominal_field_in_a_data_only_import(self):
        files = {'data.vive': 'pub domain Channel = u8\npub record Sample channel:Channel reading:u16 derive copy forget'}
        source = 'import data as d\npub fn report(n:u16):d.Sample => d.Sample(3, n)'
        self.assertEqual(report(source, [513], files=files), {'channel': 3, 'reading': 513})

    def test_unrelated_helpers_and_tags_preserve_record_construction(self):
        record = 'pub record Count value:word derive copy forget\n'
        mode = 'pub variant Mode = Count active:bool | Idle derive copy forget\n'
        extras = ('', 'pub fn ready():bool => true', mode + 'pub fn mode():Mode => Mode.Count(true)',
                  'import modes as m\npub fn mode():m.Mode => m.Mode.Count(true)',
                  'pub record Pair lo hi:u8 derive copy forget\npub fn pair(p:Pair):Pair => p')
        for extra in extras:
            files = {'types.vive': record + extra, 'modes.vive': mode}
            source = "import types as t\npub fn report(n:word):word\n  row := t.Count(n)\n"
            for reader in ("  return row.value", "  unpack row value\n  return value"):
                self.assertEqual(report(source + reader, [513], files=files), 513)
            local = record + extra + "\npub fn report(n:word):word\n  row := Count(n)\n  return row.value"
            self.assertEqual(report(local, [9], files=files), 9)

    def test_data_import_checks_transitive_declarations(self):
        files = {
            'inner.vive': 'pub fn copy(n:word) -> out:word => n',
            'data.vive': 'import inner as i\npub domain Tag = u8\npub fn read(n:word):word => i.copy(n)',
            'limits.vive': 'pub domain Limit = u16',
            'modes.vive': ('import limits as l\nimport data as d\n'
                           'pub variant Mode = Count n:d.Tag | Timed n:l.Limit derive copy forget'),
        }
        source = 'import modes as m\npub fn report():m.Mode => m.Mode.Count(7)'
        self.assertEqual(report(source, [], files=files), {'tag': 'Count', 'payload': [7]})
        files['limits.vive'] = 'pub variant Limit = Invalid item:Missing'
        with self.assertRaises(Diagnostic) as caught:
            report('import modes as m\npub fn report(n:word):word => n', [9], files=files)
        self.assertIn('Missing', caught.exception.message)

    def test_diagnostic_names_imported_type_without_rewriting_prose(self):
        files = {
            'types.vive': 'pub record Box n:word derive copy forget',
            'peer.vive': 'import types (Box as Row)\ntype found = u8\npub fn bad(x:Row):word => x',
        }
        with self.assertRaises(Diagnostic) as caught:
            request('check', path='client.vive', source='import peer\ntype found = u16', files=files)
        self.assertIn('expected word, found Row', caught.exception.message)

    def test_cycle_renders_the_selected_entry_type(self):
        source = 'import peer\npub record found n:word derive copy forget'
        peer = 'import client (found as Row)\npub fn bad(x:Row):word => x'
        with self.assertRaises(Diagnostic) as caught:
            request('check', path='client.vive', source=source, files={'peer.vive': peer})
        self.assertIn('expected word, found Row', caught.exception.message)

    def test_a_generated_type_shadows_the_issuers_type(self):
        owner = """type Lane = u16
pub family Build name Width
  type Lane = Width
  pub fn name(x:Lane):word => word(x +% 1)
"""
        source = """import owner (Build)
instantiate Build next u8
pub fn report():word => next(255)
"""
        self.assertEqual(report(source, [], files={"owner.vive": owner}), 0)

    def test_alias_fields_use_the_catalog_at_the_selection_site(self):
        source = """static for k in [A B]
  record Row{k} data:word[Width{k}::Size] tail:word
  type Columns{k} = Row{k}
  static codes Width{k}
    Size=3
  static for field i in Columns{k}(..)
    fn rank{k}_{field}():word => i
pub fn report():word => rankA_data() * 10 + rankB_tail()
"""
        self.assertEqual(report(source, []), 1)

    def test_imported_product_keeps_fields_with_private_wire_argument(self):
        provider = """packed Packet tag:u16le
pub record Box<T> id:word payload:T
pub type Message = Box<bytes<Packet>>
"""
        source = """import owner (Message)
static codes Fields
  static for field i in Message(..)
    field=i
pub fn report():word => Fields::payload
"""
        self.assertEqual(report(source, [], files={"owner.vive": provider}), 1)

    def test_escaped_in_names_a_column_before_the_separator(self):
        source = """static table Fees
  blue 17
static for (`in`, fee) in Fees
  fn `in`():word => fee
pub fn report():word => blue()
"""
        self.assertEqual(report(source, []), 17)

    def test_generated_lookups_keep_their_declaring_catalog(self):
        provider = """codes Prices = Entry=7
pub family Make(suffix)
  pub codes Tag{suffix} lookup read{suffix} by label columns label:bytes fee:u8<Prices>=Entry
    One "one"
    Two "two"
"""
        source = """import firm (Make)
codes Prices = Entry=31
static for k in [A B]
  instantiate Make(k)
  codes Flag{k} lookup flag{k} = Cold Hot{k}=7
pub fn report():word => readA("two") + 10 * flagB("HotB") + 100 * TagB::Two.fee
"""
        self.assertEqual(report(source, [], files={"firm.vive": provider}), 771)

    def test_later_aliases_keep_field_order_through_generated_parameters(self):
        source = """static for key x y in [A left right, B right left]
  record Row{key}<T> {x}:T {y}:word derive copy forget
  type Base{key}<T> = Row{key}<T>
  type Keep{key}<V> = V
static for key in [A B]
  type Pair{key} = Base{key}<word>
  type Via{key} = Keep{key}<Pair{key}>
  static for field i in Pair{key}(..)
    fn rank{key}_{field}():word => i
  static for field i in Via{key}(..)
    fn kept{key}_{field}():word => i
pub fn report():word => rankA_right() + 10 * keptB_left()
"""
        self.assertEqual(report(source, []), 11)

    def test_alias_parameter_preserves_fixed_fields_and_their_loan(self):
        source = """record T n:word derive copy forget
record Pair<L,R> fixed:L actual:R derive copy forget
type Fixed = T
type Both<T> = Pair<Fixed,T>
type Loan<T> = &Both<T>
fn read(row:Loan<u16>):word => row.fixed.n +% word(row.actual +% 1)
pub fn report(n:u16):word
  x := T(7)
  row := Both(x,n)
  return read(&row)
"""
        for constructor in ('Both', 'Both<u16>'):
            with self.subTest(constructor=constructor):
                self.assertEqual(report(source.replace('Both(x,n)', constructor + '(x,n)'), [65535]), 7)
        with self.assertRaises(Diagnostic) as caught:
            report(source.replace('Pair<Fixed,T>', 'Pair<Fixed,u16>'), [65535])
        self.assertIn("alias 'Both' erases parameter 'T'", caught.exception.message)

    def test_imported_shared_alias_can_lend_one_indexed_field_and_edit_its_sibling(self):
        files = {'fields.vive': """pub record Pair first:word second:word derive copy forget
type Shared = &word
pub fn collect(src:Shared, edit dst:word)
  dst = src
"""}
        source = """import fields (Pair, collect)
pub fn report(i:word):word
  let rows:Pair[2]
  p := Pair(42,1)
  array.fill rows p
  collect(&rows[i].first, edit rows[i].second)
  return rows[i].second
"""
        self.assertEqual(report(source, [1], files=files), 42)
        with self.assertRaises(Diagnostic):
            report(source.replace('&rows[i].first', '&rows[i].second'), [1], files=files)

    def test_an_opened_worker_field_keeps_its_index_on_assignment(self):
        source = """record Cell value:word derive copy forget
fragment Update(place dst,n:word)
  step := fn(edit rows[i].value:Cell[2],i:word):word
    value = 9
    return 0
  items:Cell[2] := [Cell(1),Cell(3)]
  v := step(edit items,n)
  dst = 100 *% items[0].value +% items[1].value +% v
pub fn report(i:word) -> result:word
  value := 11
  expand Update(result,i)
  result +%= value
"""
        self.assertEqual(report(source, [0]), 914)
        self.assertEqual(report(source, [1]), 120)
        counted = 'codes Bounds = N=2\n' + source.replace('Cell[2],i', 'Cell[Bounds::N],i')
        self.assertEqual(report(counted.replace('value', '`cell-value`'), [1]), 120)
        with self.assertRaisesRegex(Diagnostic, "assignment requires an edit"):
            report(source.replace("edit ", ""), [0])

    def test_shared_variant_alias_keeps_the_payload_width(self):
        source = """variant Event = Value n:u16 | Done derive copy forget
type Loan = &Event
fn read(event:Loan):word
  match event
    Value(n) => return word(n +% 1)
    Done => return 9
pub fn report(n:u16):word
  event := Event.Value(n)
  return read(&event)
"""
        self.assertEqual(report(source, [65535]), 0)

    def test_dependency_scalar_names_remain_lexical(self):
        for root in ('entry.vive', 'clean.vive'):
            path = HERE/root
            funcs = context.inspect(path, 'through', dependencies=True)['functions']
            self.assertEqual(set(funcs['units.vive::through']['calls']), {'units.vive::accept', 'units.vive::Ok'})
            for name, payload in (('wrapped', 3), ('assigned', 3), ('domain_wrapped', 2), ('qualified_err', 4)):
                got = request('run', path=path, entry=name, inputs=[2])
                self.assertEqual(got['observation']['result'], {'tag': 'Ok', 'payload': [payload]})

    def test_missing_local_and_qualified_scalar_calls_do_not_become_constructors(self):
        for case in json.loads((HERE/'lookup.json').read_text())['cases']:
            with self.subTest(case=case['id']):
                with self.assertRaises(Diagnostic) as caught:
                    request('check', path=HERE/'entry.vive', source=case['source'], files=case['files'])
                self.assertEqual(caught.exception.code, case['diagnostic'])
                self.assertEqual(Path(caught.exception.token.source).name, case['at'])
                self.assertIn(case['mentions'], caught.exception.message)


if __name__ == '__main__':
    unittest.main()
