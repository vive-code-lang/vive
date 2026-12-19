"""Check renamed workers, callable groups and defining-file authority."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tools.native_frontend import Diagnostic, request

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).parents[1] / 'named-exports'
CASES = json.loads((HERE / 'cases.json').read_text())


class NamedExports(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name)
        self.output = self.base / 'unit.vive'

    def replay(self, unit, *inputs, entry=None):
        return request('run', path=self.output, source=unit['core'],
                       entry=entry or unit['core_entry'], inputs=inputs)['observation']

    def test_nested_input_survives_a_live_constructor_with_the_same_fields(self):
        # The first argument stays live while the value and loan resolve the same dotted path.
        path = self.base / 'offer.vive'
        path.write_text("""record Bid else:word derive copy forget
record Offer bid:Bid derive copy forget
record Lot offer:Offer derive copy forget
signature Cell(bid:Bid)
signature Row(..offer:Cell)
fn peek(y:&word) -> value:word
  ref.word value y
fn sum(x:Lot, a b:word):word => a +% b
fn quote(.._frame3:Row):word
  return sum(Lot(Offer(Bid(73))), _frame3.offer.bid.else, peek(&_frame3.offer.bid.else))
pub fn run(n:word):word => quote(Bid(n))
""")
        unit = request('emit-core-export', path=path, entry='run', outputDir=self.base)
        self.assertEqual(self.replay(unit, 7)['result'], 14)

    def test_reopen_preserves_quoted_names_in_a_column_and_its_reader(self):
        path = self.base / 'quote.vive'
        path.write_text("""type `Price-unit` = word
record `Lane-2` `unit-price`:`Price-unit` derive copy forget
table `rate-book`
  columns amount:u8
  7
proc raw in row-id:`Lane-2` fee?:`Price-unit` ok = fee err =
  read.place fee row-id unit-price
  return ok
end
fn cost<`Price-int`:integer>(row:`Lane-2`, extra:`Price-int`):word => word(raw(row)) +% word(extra)
pub fn run():word => cost<word>(`Lane-2`(`rate-book`::amount[0]), 2)
""")
        unit = request('emit-core-export', path=path, entry='run', outputDir=self.base)
        self.assertEqual(self.replay(unit)['result'], 9)

    def test_reopen_preserves_type_operands_in_physical_instructions(self):
        source = """type `Lane-2` = u16
proc width-of<T> in out?:word ok = out err =
  type.size out T
  return ok
end
pub proc size in total?:word ok = total err =
  locals first:word second:word
  type.size first `Lane-2`
  call width-of<`Lane-2`> second ?
  add total first second
  return ok
end
"""
        unit = request('emit-core-export', path='sizes.vive', source=source, entry='size')
        self.assertEqual(self.replay(unit)['result'], 4)

    def test_reexport_fingerprint_follows_the_defining_worker(self):
        worker = 'fn hidden():word => 7\npub fn stamp():word => hidden()'
        files = {'north.vive': worker, 'south.vive': worker,
                 'via.vive': 'pub import north (stamp as relay)'}
        fields = dict(path=self.base / 'app.vive', files=files,
                      source='pub import north (stamp as first)\npub import via (relay as second)')
        selected = request('api', entry='second', **fields)
        files['north.vive'] = worker.replace('hidden', 'renamed')
        self.assertEqual(request('api', entry='second', **fields), selected)
        files['via.vive'] = 'pub import south (stamp as relay)'
        changed = request('api', entry='second', **fields)
        self.assertNotEqual(changed['fingerprint'], selected['fingerprint'])
        first, second = request('api', **fields)['functions']
        self.assertEqual(changed['functions'], [second])
        self.assertEqual((first['definition'], second['definition']),
                         ('north.vive#stamp', 'south.vive#stamp'))

    def test_reexport_resolves_import_labels_before_alias_checks(self):
        (self.base / 'rates.vive').write_text('pub fn `unit-cost`(n:word):word => n +% 3\n'
                                              'pub variant `rate-kind` = Paid n:word | Free\n')
        (self.base / 'shelf.vive').write_text(
            'pub import rates (`unit-cost` as `price`, `rate-kind` as Rate)\n')
        path = self.base / 'client.vive'
        path.write_text("""import shelf (price as `item-cost`, Rate)
pub fn run(i:word):word
  charge := `item-cost`(i)
  item := Rate.Paid(charge)
  match item
    Paid(n) => return n +% Rate::Free
    Free => return 0
""")
        unit = request('emit-core-export', path=path, entry='run', outputDir=self.base)
        self.assertEqual(self.replay(unit, 7)['result'], 11)
        path.write_text('import shelf (price as `word`)\npub fn run(i:word):word => word(i)\n')
        with self.assertRaisesRegex(Diagnostic, 'primitive numeric conversion'):
            request('run', path=path, entry='run', inputs=[7])

    def test_imported_frame_fields_keep_their_width_in_copied_core(self):
        path = self.base / 'client.vive'
        path.write_text("""import hue (Shade as Tone, Cell)
pub frame State x:Cell<Tone> spare:word
  expose spare
  state ready spare x
proc advance(%State.ready)
  x.value +%= 1
pub fn run():word
  x := Cell<Tone>(255)
  spare := 3
  invoke advance(x, spare)?
  return word(x.value)
""")
        for width, expected in [('u8', 0), ('u16', 256)]:
            (self.base / 'hue.vive').write_text(
                f'pub type Shade = {width}\npub record Cell<T> value:T derive copy forget\n')
            unit = request('emit-core-export', path=path, entry='run', outputDir=self.base)
            self.assertEqual(self.replay(unit)['result'], expected)

    def test_export_can_read_local_and_imported_columns(self):
        (self.base / 'rates.vive').write_text('pub codes Price columns fee:word\n  Low 7\n  High 13\n'
                                              'pub table fee u16\n  81 82\n')
        path = self.base / 'quote.vive'
        local = 'table Rate\n  columns fee:u16\n  7\n  13\n'
        for header in [local, 'import "rates.vive" as Rate\n' + local,
                       'import "rates.vive" (Price as Rate)\n']:
            path.write_text(header + 'pub fn quote(i:word):word => word(Rate::fee[i])\n')
            unit = request('emit-core-export', path=path, entry='quote',
                           exportName='rate', outputDir=self.base)
            self.output.write_text(unit['core'])
            result = request('run', path=self.base / 'caller.vive',
                             source='import "unit.vive" (rate)\npub fn main():word => rate(1)\n')
            self.assertEqual(result['observation']['result'], 13)

    def test_renamed_row_table_keeps_its_offsets(self):
        path = ROOT / 'core/tests/integration/compatibility/1.0/status.vive'
        unit = request('emit-core-export', path=path, entry='checksum',
                       exportName='sum_bytes', outputDir=self.base)
        self.assertEqual(self.replay(unit, 'hex:0002', entry='sum_bytes')['result'], 255)
        self.assertEqual(self.replay(unit, 'hex:0001', entry='sum_bytes')['result'], 0)

    def test_export_keeps_the_checked_progress_promise(self):
        path = self.base / 'step.vive'
        path.write_text('pub fn step cold [deadlock_free](n:word):word => n +% 1\n')
        unit = request('emit-core-export', path=path, entry='step', outputDir=self.base)
        roles = request('api', path=self.output, source=unit['core'])['functions']
        self.assertEqual(roles, request('api', path=path)['functions'])
        self.assertEqual(self.replay(unit, 9)['result'], 10)

    def test_export_replays_quoted_names_and_nested_role_paths(self):
        source = """signature Rates `unit-cost`:word
pub fn `quote-price`(..`base-prices`:Rates) -> `true`:word => `base-prices`.`unit-cost`
"""
        unit = request('emit-core-export', path='prices.vive', source=source, entry='quote-price',
                       outputDir=self.base)
        self.assertEqual(self.replay(unit, 15)['result'], 15)

    def test_captured_else_and_refusal_target_survive_export(self):
        source = """pub fn run(`else`:word):word
  divide := fn(else_:word):word => else_ / `else`
  let next:word
  invoke divide(16, next) else refused
  return next
  refused:
  return 123
"""
        unit = request('emit-core-export', path='divide.vive', source=source, entry='run',
                       outputDir=self.base)
        for x, expected in [(8, 2), (0, 123)]:
            result = request('run', path='divide.vive', source=source, entry='run', inputs=[x])
            self.assertEqual(result['observation']['result'], expected)
            self.assertEqual(self.replay(unit, x), result['observation'])

    def test_match_places_can_share_the_call_and_with_keywords(self):
        source = """variant Choice = One value:word | Empty derive forget
fn step(take `call`:Choice):Choice
  match `call`
    One(n) => return One(n +% 1)
    Empty => return Empty()
fn pick(take `with`:Choice):word = core(out)
  match call step `with` with One out -> hit | Empty -> miss
  hit: return ok
  miss: set out 9
  return ok
end
pub fn run(x:word):word
  if x == 0 return pick(Choice.Empty())
  return pick(Choice.One(x))
"""
        unit = request('emit-core-export', path='match.vive', source=source, entry='run',
                       outputDir=self.base)
        self.assertEqual(self.replay(unit, 7)['result'], 8)
        self.assertEqual(self.replay(unit, 0)['result'], 9)

    def test_variant_tag_and_private_slot_can_both_be_named_else(self):
        source = """variant Choose = else value:word | Zero derive copy forget
fn make(`else`:word):Choose
  if `else` == 0 return Zero()
  item := Choose.`else`(`else`)
  with edit item as `else`(n)?
    n = n +% 1
  return move item
fn pick(n:word):word = core(`else`)
  match call make n with else `else` -> hit | Zero -> empty
  hit: return ok
  empty: set `else` 123
  return ok
end
pub fn run(x:word):word => pick(x)
"""
        unit = request('emit-core-export', path='tag.vive', source=source, entry='run',
                       outputDir=self.base)
        for x, expected in [(8, 9), (0, 123)]:
            result = request('run', path='tag.vive', source=source, entry='run', inputs=[x])
            self.assertEqual(result['observation']['result'], expected)
            self.assertEqual(self.replay(unit, x), result['observation'])

    def test_selected_method_resolves_quoted_contract_and_assignment(self):
        source = """methods `read-key`.`get-item` as `read-item`
interface `read-key`<`Item`>
  fn `get-item`(self:&Self):`Item`
record Row value:word derive copy forget
fn pick(box:&Row):word => box.value
impl `read-key`<word> for Row
  `get-item` = pick
pub fn run(x:word):word
  using p := Row(x)
  return p.`read-item`()
"""
        unit = request('emit-core-export', path='selected.vive', source=source, entry='run',
                       outputDir=self.base)
        self.assertEqual(self.replay(unit, 17)['result'], 17)

    def test_quoted_type_names_survive_nested_specialization(self):
        source = """type `Amount` = word
record `slot-box`<`T`> value:`T` derive copy forget
variant `Reply` = Row item:`slot-box`<Amount> | Empty
pub fn run(n:word):word
  x := Reply.Row(`slot-box`(n))
  match x
    Row(item) => return item.value
    Empty => return 0
"""
        unit = request('emit-core-export', path='nested.vive', source=source, entry='run',
                       outputDir=self.base)
        self.assertEqual(self.replay(unit, 41)['result'], 41)

    def test_export_keeps_the_owner_of_a_typed_empty_value(self):
        path = self.base / 'client.vive'
        path.write_text("""import hue (Item as T)
pub fn get<T>():hue.Item
  return ..0
pub fn run():word
  item := get<u8>()
  return item.n
""")
        for provider, expected in [
            ('pub opaque record Item read n:word derive copy forget zero(n: 7)', 7),
            ('opaque record Box<X> read n:word derive copy forget zero(n: 13)\n'
             'pub type Item = Box<word>', 13),
            ('pub opaque record Box<X> read n:word derive copy forget zero(n: 11)\n'
             'record Child x:word derive copy forget\npub type Item = Box<Child>', 11),
        ]:
            (self.base / 'hue.vive').write_text(provider)
            unit = request('emit-core-export', path=path, entry='run', outputDir=self.base)
            self.assertEqual(self.replay(unit)['result'], expected)

    def test_empty_grants_keep_alias_arguments_distinct_from_parameters(self):
        path = self.base / 'client.vive'
        for kid in ('record Kid x:word derive copy forget', 'type Kid = u8'):
            path.write_text(kid + """
opaque record Box<X,Y> read n:word derive copy forget zero(n: 11)
type Member = Kid
type Item<X> = Box<Member,X>
fn make<Kid>():Item<Kid>
  return ..0
fn physical<Box,Kid>():Item<Kid> = core(result)
  call ..0<Box<Member,Kid>> result ?
  return ok
end
pub fn run():word
  a := make<u8>()
  b := physical<u16,u32>()
  return a.n +% b.n
""")
            unit = request('emit-core-export', path=path, entry='run', outputDir=self.base)
            self.assertEqual(self.replay(unit)['result'], 22)

    def test_quoted_case_and_payload_keep_distinct_initializers(self):
        source = """variant Phase
  `derive` `else`:word=7
  Done
  derive forget zero(`else`: 3)
fn phase(n:word):Phase
  if n == 0 return ..0
  return Phase.`derive`()
pub fn run(n:word):word
  item := phase(n)
  match item
    `derive`(v) => return v
    Done => return 0
"""
        unit = request('emit-core-export', path='phase.vive', source=source, entry='run',
                       outputDir=self.base)
        self.assertEqual(self.replay(unit, 0)['result'], 3)
        self.assertEqual(self.replay(unit, 1)['result'], 7)

    def test_selected_child_named_derive_keeps_both_paths(self):
        source = """record Body n:word derive copy forget
record Choice `derive`(*):Body derive copy forget
pub fn run(x:word):word
  using v := Choice(Body(x))
  return v.n +% v.`derive`.n
"""
        unit = request('emit-core-export', path='child.vive', source=source, entry='run',
                       outputDir=self.base)
        self.assertEqual(self.replay(unit, 8)['result'], 16)

    def test_private_window_bound_keeps_the_literal_bytes(self):
        source = """fn first(xs:bytes):word => xs[0]
fn nth(`else`:word):word => first("@`else`"[`else`,1])
pub fn run(n:word):word => nth(n)
"""
        unit = request('emit-core-export', path='window.vive', source=source, entry='run',
                       outputDir=self.base)
        self.assertEqual(self.replay(unit, 1)['result'], ord('`'))

    def test_protected_roles_keep_the_group_lender_on_replay(self):
        source = """signature Parts(value:&word)
pub fn lend(..`else`:Parts) -> `true`:&word@`else`.value = core
  borrow.place `true` `else`.value
  return ok
end
fn read(`true`:&word):word = core(`false`)
  ref.word `false` `true`
  return ok
end
pub fn pick(`false`:word):word
  if false return 0
  ptr := lend(&`false`)
  return read(ptr)
"""
        unit = request('emit-core-export', path='loan.vive', source=source, entry='pick', outputDir=self.base)
        self.assertEqual(self.replay(unit, 19)['result'], 19)
        with self.assertRaisesRegex(Diagnostic, 'Boolean literal'):
            request('check', path='loan.vive', source=source.replace('core(`false`)', 'core(false)'))

    def test_quoted_lender_and_anonymous_body_slot_survive_export(self):
        source = """record Row else:word derive copy forget
pub fn get(`else`:&Row) -> value:&word@`else` => &`else`.`else`
pub fn extract(x:&word):word = core(`else`)
  ref.word `else` x
  return ok
end
pub fn run(x:word):word
  row := Row(x)
  ptr := get(&row)
  return extract(ptr)
"""
        unit = request('emit-core-export', path='run.vive', source=source, entry='run',
                       outputDir=self.base)
        self.assertEqual(self.replay(unit, 8)['result'], 8)

    def test_invalid_names_leave_existing_output_and_map_untouched(self):
        source = self.base / 'step.vive'
        source.write_text('pub fn next(n:word):word\n  return n + 1\n')
        mapping = self.base / 'map.json'
        self.output.write_text('previous source')
        mapping.write_text('previous map')
        for name in [*CASES['invalid_names'], 'word', 'get-value']:
            with self.subTest(name=name):
                run = subprocess.run([ROOT / 'vive', 'emit-core-export', source, '--entry', 'next',
                                      '--export-name', name, '--output', self.output, '--map', mapping],
                                     capture_output=True, text=True)
                self.assertNotEqual(run.returncode, 0)
                self.assertEqual(self.output.read_text(), 'previous source')
                self.assertEqual(mapping.read_text(), 'previous map')

    def test_export_name_can_displace_a_generated_worker(self):
        source = """pub fn run(n:word):word
  step := fn(k:word):word => k +% 1
  return step(n)
pub fn client(n:word):word => run(n) +% 2
"""
        unit = request('emit-core-export', path='math.vive', source=source,
                       entry='run', exportName='_closure_3_run_0')
        self.assertEqual(self.replay(unit, 5, entry='_closure_3_run_0')['result'], 6)
        self.assertEqual(self.replay(unit, 5, entry='client')['result'], 8)

    def test_generated_main_respects_selected_names(self):
        (self.base / 'dep.vive').write_text('pub table data u8\n  7\n')
        path = self.base / 'launch.vive'
        for alias, entry in [('_frame_main', 'main'), ('main', 'start')]:
            path.write_text(f'import dep (data as {alias})\npub fn {entry}(n:word):word => n +% {alias}[0]\n')
            opts = dict(path=path, entry=entry, outputDir=self.base)
            unit = request('emit-core', inputs=[2], **opts)
            self.assertEqual(self.replay(unit)['result'], 9)
            with self.assertRaisesRegex(Diagnostic, 'S_DUPLICATE'):
                request('emit-core-export', exportName=alias, **opts)

    def test_imported_signature_can_type_either_exit_privately(self):
        defs = self.base / 'layout.vive'
        path = self.base / 'quote.vive'
        for ok, err, body, field in [('x,out:Key', 'x', '', 'result'),
                                     ('x', 'x,out:Key', '  fail\n', 'error')]:
            defs.write_text(f'domain Key = 1..=8\npub signature Read(x:word,out) ok({ok}) err({err})\n')
            path.write_text('import "layout.vive" (Read)\npub proc get:Read\n  out = 7\n' + body)
            unit = request('emit-core-export', path=path, entry='get', outputDir=self.base)
            self.assertEqual(self.replay(unit, 1)[field], 7)

    def test_scalar_launcher_finds_public_domains_behind_a_relay(self):
        source = ('import std.byte_width (Width)\ndomain Weight = 1..=15\n'
                  'pub fn due(q:Weight,n:Width):word => word(q) +% word(n)\n')
        owner = self.base / 'price.vive'
        owner.write_text(source)
        relay = self.base / 'relay.vive'
        relay.write_text('pub import "price.vive" (due)\n')
        opts = dict(path=relay, entry='due', inputs=[7, 3], outputDir=self.base)
        with self.assertRaisesRegex(Diagnostic, "public name for the domain of 'q'"):
            request('emit-core', **opts)
        owner.write_text(source + 'pub type Units = Weight\n')
        unit = request('emit-core', **opts)
        self.assertEqual(self.replay(unit)['result'], 10)

    def test_scalar_launcher_uses_an_imported_alias_in_a_copied_module(self):
        (self.base / 'units.vive').write_text('domain Weight = 1..=15\npub type Units = Weight\n')
        price = self.base / 'price.vive'
        price.write_text('import "units.vive" (Units as Cost)\npub fn due(q:Cost):word => word(q)\n')
        unit = request('emit-core', path=price, entry='due', inputs=[7], outputDir=self.base)
        price.unlink()
        self.assertEqual(self.replay(unit)['result'], 7)

    def test_generated_main_preserves_types_and_tables(self):
        path = self.base / 'price.vive'
        opts = dict(path=path, entry='price', outputDir=self.base)
        for decl, read, expected in [('type main = u16', 'main(n)', 1),
                                     ('table main u8\n  2 5', 'main[n]', 5)]:
            path.write_text(f'pub {decl}\npub fn price(n:word):word => word({read})\n')
            unit = request('emit-core', inputs=[1], **opts)
            self.assertEqual(self.replay(unit)['result'], expected)
            with self.assertRaisesRegex(Diagnostic, 'S_DUPLICATE'):
                request('emit-core-export', exportName='main', **opts)
            binary = self.base / 'price'
            subprocess.run([ROOT / 'vive', 'build', path, '--entry', 'price',
                            '--inputs', '1', '-o', binary], check=True)
            self.assertEqual(json.loads(subprocess.check_output([binary]))['rows'][0]['word'], expected)

    def test_local_aliases_respect_selected_imports(self):
        (self.base / 'dep.vive').write_text('fn hidden(x:word):word\n  return x + 1\n'
                                            'pub fn step(x:word):word\n  return hidden(x)\n')
        path = self.base / 'main.vive'
        path.write_text('import "dep.vive" (step as advance)\n'
                        'pub fn go(x:word):word\n  return advance(x)\n')
        def emit(name):
            return request('emit-core-export', path=path, entry='go', exportName=name, outputDir=self.base)
        with self.assertRaisesRegex(Diagnostic, 'S_DUPLICATE'):
            emit('advance')
        self.assertEqual(self.replay(emit('hidden'), 7)['result'], 8)

    def test_relocated_match_can_infer_an_unpublished_result_type(self):
        (self.base / 'dep.vive').write_text('import std.result (Result)\n'
            'pub fn reply<T>(val x:T):Result<T,word> => Result.Ok(x)\n')
        client = self.base / 'nested' / 'client.vive'
        client.parent.mkdir()
        client.write_text('import "../dep.vive" (reply)\n'
                          'pub fn go(x:word):word\n'
                          '  match reply(x)\n'
                          '    Ok(value) => return value\n'
                          '    Err(error) => return error\n')
        unit = request('emit-core-export', path=client, entry='go', outputDir=self.base)
        self.assertEqual(self.replay(unit, 7)['result'], 7)

    def test_frame_groups_replay_in_the_working_directory(self):
        path = self.base / 'steps #1.vive'
        path.write_text('pub fn plus(x:word):word\n  return x + 1\n'
                        'pub fn twice(x:word):word\n  return x * 2\n')
        for bundle in (True, False):
            rows = request('export-group', path=path, entries=['twice', 'plus'], bundle=bundle)['entries']
            for row, expected in zip(rows, (14, 8), strict=True):
                self.assertEqual(row['api'], request('api', path=path, entry=row['entry']))
                run = request('run', path='entry.vive', source=row['core'], entry=row['core_entry'], inputs=[7])
                self.assertEqual(run['observation']['result'], expected)

    def test_generic_alias_renames_local_calls_and_keeps_bounds(self):
        source = ('pub fn pass<K:key>(x:word):word\n  return x\n'
                  'pub fn go(x:word):word\n  return pass<word>(x)\n')
        entry = dict(path='app.vive', source=source, entry='pass')
        unit = request('emit-core-export', exportName='keep', **entry)
        row, = request('api', path=self.output, source=unit['core'], entry=unit['core_entry'])['functions']
        self.assertEqual((row['name'], row['type_params']), ('keep', ['K']))
        self.assertEqual([r['kind'] for r in row['requires']], ['key'])
        self.assertEqual(self.replay(unit, 25, entry='go')['result'], 25)
        with self.assertRaisesRegex(RuntimeError, 'plain ASCII identifier'):
            request('emit-core-export', exportName='keep<K:key>', **entry)

    def test_reexported_generic_keeps_its_definition(self):
        path = ROOT / 'core/tests/integration/callable/generic.vive'
        generic, concrete = request('export-group', path=path, outputDir=self.base,
                                    entries=['round_trip', 'exercise'])['entries']
        request('check', path=self.output, source=generic['core'])
        self.assertEqual(self.replay(concrete, 12)['result'], 12)

    def test_fixed_inputs_skip_vacant_formals(self):
        source = ('pub proc difference in x:word z y:word ok x z:word y err x y\n'
                  '  sub z y x\n  return ok\nend\n')
        unit = request('emit-core', path='math.vive', source=source, entry='difference', inputs=[3, 15])
        self.assertEqual(self.replay(unit)['result'], 12)

    def test_bound_frame_keeps_generic_main_under_a_fresh_name(self):
        source = ('fn main<T>(x:T):T\n  return x\n'
                  'pub fn go(x:word):word\n  return main<word>(x)\n'
                  'fn _frame_main(x:word):word\n  return x + 1\n')
        unit = request('emit-core', path='app.vive', entry='go', inputs=[8], source=source)
        self.assertEqual(self.replay(unit)['result'], 8)

    def test_export_keeps_interface_bindings_and_private_captures(self):
        examples = ROOT / 'core/tests/integration/callable'
        for file, entry, alias, expected in [('generic', 'exercise', 'exercise', 12),
                                             ('private', 'capture', 'collect', 42)]:
            with self.subTest(file=file):
                unit = request('emit-core-export', path=examples / (file + '.vive'),
                               entry=entry, exportName=alias, outputDir=self.base)
                self.assertEqual(self.replay(unit, 12)['result'], expected)

    def test_generic_export_uses_the_callers_receiver(self):
        unit = request('emit-core-export', path=ROOT / 'core/std/accumulate.vive',
                       entry='accumulate_bytes', exportName='fold', outputDir=self.base)
        (self.base / 'fold.vive').write_text(unit['core'])
        client = """import std.accumulate (Accumulate)
import fold (fold)
record Total n:word derive copy forget
fn push(edit s:Total, v:word)
  s.n = s.n + v
fn current(s:&Total) -> value:&word@s => &s.n
impl Accumulate<word> for Total
  push = push
  current = current
pub fn sum(x:word):word
  state := Total(x)
  fold(edit state, "A")
  return state.n
"""
        result = request('run', path=self.output, source=client, entry='sum', inputs=[7])
        self.assertEqual(result['observation']['result'], 72)

    def test_export_keeps_nominal_overrides_ahead_of_defaults(self):
        provider = self.base / 'ops.vive'
        override = """pub record Box n:word derive copy forget
fn chosen(x:Box):word => x.n +% 19
bind price<Box> chosen
"""
        for modifier in ('policy ', ''):
            default = f"""pub {modifier}proc price<T>(read x:T, out?:word) ok = out err =
  set out 13
  return ok
end
"""
            provider.write_text(default if modifier else default + override)
            result = request('emit-core-export', path=provider, entry='price',
                             exportName='quote', outputDir=self.base)
            (self.base / 'saved.vive').write_text(result['core'])
            owner = 'import ops (price)\n' + override if modifier else 'import ops (Box)\n'
            client = 'import saved (quote)\n' + owner + 'pub fn ask(n:word):word => quote(Box(n))\n'
            run = request('run', path=self.output, source=client, entry='ask', inputs=[11])
            self.assertEqual(run['observation']['result'], 30)

    def test_saved_frames_share_nominals_and_written_alias_arguments(self):
        provider = self.base / 'ops.vive'
        provider.write_text("""pub record Box<I> n:word derive copy forget
pub type Key<I> = Box<I>
pub fn make(n:word):Box<word> => .(n)
pub fn key(n:word):Key<u8> => .(n)
pub fn extent<T>(k:Key<T>, fallback:T):word => sizeof<T>()
""")
        unit = request('emit-core-export', path=provider, entry='make',
                       exportName='build', outputDir=self.base)
        self.assertEqual([(m['source'], m['line']) for m in unit['mappings']], [(str(provider), 3)])
        (self.base / 'box.vive').write_text(unit['core'])
        rows = request('export-group', path=provider, entries=['key', 'extent'],
                       outputDir=self.base)['entries']
        for row in rows:
            (self.base / (row['entry'] + '.vive')).write_text(row['core'])
        client = """import ops (Box)
import box (build)
import key (key)
import extent (extent)
fn rank<T>(x:T):word => 13
fn price(x:Box<word>):word => x.n +% 19
bind rank<Box<word>> price
pub fn cost(n:word):word => rank(build(n))
pub fn width(n:word):word => extent(key(n), 0)
"""
        for entry, expected in [('cost', 30), ('width', 1)]:
            with self.subTest(entry=entry):
                result = request('run', path=self.output, source=client, entry=entry, inputs=[11])
                self.assertEqual(result['observation']['result'], expected)

    def test_saved_frame_accepts_the_original_packet(self):
        provider = self.base / 'packet.vive'
        provider.write_text("""pub frame Packet x:word
  expose x
pub proc step(%Packet) ok(=) err(=)
  x = x +% 7
pub signature Path(%Packet) ok(=) err(=)
pub proc relay:Path
  invoke step(..)?
""")
        client = """import packet (Packet)
import saved (advance)
pub proc forward(%Packet) ok(=) err(=)
  invoke advance(..)?
"""
        for entry in ('step', 'relay'):
            with self.subTest(entry=entry):
                unit = request('emit-core-export', path=provider, entry=entry,
                               exportName='advance', outputDir=self.base)
                (self.base / 'saved.vive').write_text(unit['core'])
                request('check', path=self.output, source=client)

    def test_caller_can_bind_an_imported_policy_on_a_helper_local_type(self):
        (self.base / 'policy.vive').write_text("""pub policy proc rank<A,B>(read a:A, read b:B, out?:word) ok = out err =
  set out 13
  return ok
end
""")
        path = self.base / 'issuer.vive'
        path.write_text("""import policy (rank)
pub record Box n:word derive copy forget
fn quote<T>(x:T):word => rank(x, Box(19))
pub fn ask<T>(x:T):word => quote(x)
""")
        unit = request('emit-core-export', path=path, entry='ask', outputDir=self.base)
        (self.base / 'saved.vive').write_text(unit['core'])
        client = """import policy (rank)
import issuer (Box)
import saved (ask)
record Item n:word derive copy forget
fn chosen(a:Item, b:Box):word => a.n +% b.n
bind rank<Item,Box> chosen
pub fn cost(n:word):word => ask(Item(n))
"""
        result = request('run', path=self.output, source=client, entry='cost', inputs=[11])
        self.assertEqual(result['observation']['result'], 30)

    def test_bound_launcher_uses_the_original_type_in_an_import_cycle(self):
        issuer = self.base / 'issuer.vive'
        issuer.write_text("""import rates (rank)
pub record Box n:word
fn inside<T>(n:word):word => rank<T>(n)
pub fn ask(n:word):word => inside<Box>(n)
""")
        (self.base / 'rates.vive').write_text("""import issuer (Box)
pub fn rank<T>(n:word):word => 13
fn chosen(n:word):word => n +% 19
bind rank<Box> chosen
""")
        unit = request('emit-core', path=issuer, entry='ask', inputs=[11], outputDir=self.base)
        self.assertEqual(self.replay(unit)['result'], 30)

    def test_peer_access_stays_with_the_original_file(self):
        owner = self.base / 'owner.vive'
        owner.write_text('fn adjust open in peer.vive(x:word):word\n  return x + 1\n')
        peer = self.base / 'peer.vive'
        peer.write_text('import "owner.vive"\npub fn bridge(n:word):word\n  return adjust(n)\n')
        unit = request('emit-core-export', path=peer, entry='bridge', exportName='visit', outputDir=self.base)
        self.assertEqual(self.replay(unit, 8)['result'], 9)
        with self.assertRaisesRegex(Diagnostic, 'adjust'):
            request('check', path=self.output, source=peer.read_text())

    def test_peer_grant_keeps_the_scoped_owners_nominal_identity(self):
        (self.base / 'dense.vive').write_text("""pub opaque record Store<K> value:K
pub opaque record Cursor<K> open in peer.vive align 8 anchored Store<K> left:word
pub fn new(n:word):Store<word> => Store<word>(n)
pub fn start(s:&Store<word>) -> it:Cursor<word>@s => Cursor<word>(s.value)
""")
        peer = self.base / 'peer.vive'
        peer.write_text("""import dense as d
pub fn size<K>(s:&d.Store<K>, it:d.Cursor<K>@s):word => it.left
pub fn run(n:word):word
  using store := d.new(n)
  using parent := &store
  using it := d.start(parent)
  return size(parent, it)
""")
        unit = request('emit-core-export', path=peer, entry='run', exportName='visit', outputDir=self.base)
        self.assertEqual(self.replay(unit, 19)['result'], 19)
        with self.assertRaisesRegex(Diagnostic, 'private'):
            request('check', path=self.output, source=peer.read_text())

    def test_selected_provider_survives_relocation(self):
        (self.base / 'step.vive').write_text('pub fn next(n:word):word\n  return n + 1\n')
        provider = self.base / 'worker "A".vive'
        provider.write_text('pub import "step.vive" (next as adjust)\n')
        source = self.base / 'source.vive'
        source.write_text("""import proc adjust
pub interface run
  fn value(self:Self):word
pub fn run(n:word):word => adjust(n)
""")
        moved = self.base / 'moved'
        moved.mkdir()
        args = dict(path=source, providerFiles=[str(provider)], entry='run', outputDir=moved)
        exported = [(request('emit-core-export', exportName=name, **args), [19])
                    for name in ('visit', '_source', '_provider0')]
        bound = request('emit-core', inputs=[19], **args)
        for unit, inputs in exported + [(bound, [])]:
            result = request('run', path=moved / 'entry.vive', entry=unit['core_entry'],
                             source=unit['core'], inputs=inputs)
            self.assertEqual(result['observation']['result'], 20)

    def test_build_binds_a_service_with_forwarded_channel_grants(self):
        (self.base / 'port.vive').write_text('import std.channel\n'
            'pub proc close in tag:word out?:word @tx ok tag out err tag\n'
            '  set out tag\n  channel.close-tx\n  return ok\nend\n')
        relay = self.base / 'relay.vive'
        relay.write_text('pub import "port.vive" (close as finish)\n')
        binary = self.base / 'close'
        subprocess.check_output([ROOT / 'vive', 'build', relay, '--entry', 'finish',
                                 '--inputs', '9', '-o', binary])
        self.assertEqual(json.loads(subprocess.check_output([binary]))['rows'][0]['word'], 9)

    def test_generated_service_keeps_launch_grants(self):
        service = ROOT / 'core/examples/service.vive'
        item, = request('export-group', path=service, entries=['main'], bundle=True, outputDir=self.base)['entries']
        (self.base / 'bundle.vive').write_text(item['core'])
        entry = self.base / 'runner.vive'
        entry.write_text('pub import "bundle.vive" (bundle_entry_0 as main)\n')
        subprocess.check_output([ROOT / 'vive', 'check-exe', entry])
        result = json.loads(subprocess.check_output([ROOT / 'vive', 'run', entry]))
        unit = request('emit-core', path=entry, entry='main', inputs=[], outputDir=self.base)
        self.output.write_text(unit['core'])
        self.assertEqual(json.loads(subprocess.check_output([ROOT / 'vive', 'run', self.output, '--observe'])), result)
        binary = self.base / 'service'
        subprocess.check_output([ROOT / 'vive', 'build', entry, '-o', binary])
        self.assertEqual(json.loads(subprocess.check_output([binary])), result)
        self.assertEqual(result['channel']['received'], [713])
        self.assertEqual(result['rows'][0]['word'], 713)


if __name__ == '__main__':
    unittest.main()
