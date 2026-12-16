"""Checked-source replies preserve full snapshots, validation and boundaries."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tools.native_frontend import request
from surface.tools import context, edit
from surface.tools.core_interface import ProviderSource

FORMATS = ('structured', 'source', 'auto')
FILES = {
    'entry.vive': 'module client\nimport units as u\nimport extra\npub fn run(n:u.N):u.N => u.inc(n)?\n',
    'units.vive': 'module units\npub domain N = 0..=7\nfn hidden(n:N):N => N(word(n) + 1)\n'
                  'pub fn inc(n:N):N => hidden(n)?\n',
    'extra.vive': 'module extra\ndomain Other = 0..=7\nfn unused(n:Other):Other => n # café 🍋\n',
}


def public_call(path):
    api = request('api', path=path, entry='run')
    call = request('run', path=path, entry='run', inputs=[3])
    return api, call['observation']


def write_files(root, files=FILES):
    for name, text in files.items():
        path = root/name; path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
    return root/'entry.vive'


def review_build(source):
    return request("api", path="entry.vive", source="pub import owner (Build)",
                   files={"owner.vive": source})


class ContextFormats(unittest.TestCase):
    def test_complete_source_includes_unused_private_files_and_roundtrips(self):
        with tempfile.TemporaryDirectory() as directory, tempfile.TemporaryDirectory() as restored:
            path = write_files(Path(directory))
            result = context.inspect(path, 'run', output_format='source')
            self.assertEqual(result['files'], FILES)
            self.assertEqual(result['format'], 'source')
            self.assertEqual(result['revision_scope'], 'complete-module-source-graph')
            self.assertEqual(result['validation'], 'surface-check-passed')
            self.assertEqual(result['boundaries']['core_admission'], 'checked')
            self.assertEqual(result['revision'], edit.inspect(path, 'run')['revision'])
            copied = write_files(Path(restored), result['files'])
            self.assertEqual(public_call(path), public_call(copied))
            self.assertEqual({name:(path.parent/name).read_text() for name in FILES}, FILES)

    def test_in_root_symlink_contents_reconstruct_under_logical_import_names(self):
        with tempfile.TemporaryDirectory() as directory, tempfile.TemporaryDirectory() as restored:
            root=Path(directory);path=write_files(root)
            (root/'units.vive').rename(root/'implementation.vive')
            (root/'units.vive').symlink_to('implementation.vive')
            source=context.inspect(path,'run',output_format='source')
            self.assertEqual(source['files'],FILES)
            self.assertEqual(source['revision'],edit.inspect(path,'run')['revision'])
            copied = write_files(Path(restored), source['files'])
            self.assertEqual(public_call(path), public_call(copied))
            # The returned revision binds the original checkout, including its
            # canonical paths; materialized copies need not share that revision.
            self.assertNotEqual(context.inspect(copied,'run')['revision'],source['revision'])
            self.assertTrue((root/'units.vive').is_symlink())

    def test_default_schema_and_both_auto_choices(self):
        for large in (False, True):
            with self.subTest(large=large), tempfile.TemporaryDirectory() as directory:
                path = Path(directory)/'entry.vive'
                text = 'pub domain N = 0..=7\npub fn run(n:N):N => n\n'
                if large:text += '\n'.join(f'fn unrelated{i}(n:N):N => n' for i in range(80))
                path.write_text(text)
                structured = context.inspect(path, 'run')
                self.assertEqual(structured, context.inspect(path, 'run', output_format='structured'))
                self.assertNotIn('format', structured)
                source = context.inspect(path, 'run', output_format='source')
                chosen = context.inspect(path, 'run', output_format='auto')
                self.assertEqual(chosen, structured if large else source)
                self.assertLessEqual(len(context.serialized(chosen).encode('utf-8')),
                                    min(len(context.serialized(r).encode('utf-8')) for r in (structured, source)))

    def test_invalid_selections_cannot_hide_behind_a_full_source_reply(self):
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory))
            for output_format in FORMATS:
                for entry, expand in [('absent',()), ('run',('absent',))]:
                    with self.subTest(output_format=output_format, entry=entry), self.assertRaises(edit.EditError) as caught:
                        context.inspect(path, entry, expand, output_format=output_format)
                    self.assertEqual(caught.exception.code, 'E_ENTRY')
            with self.assertRaises(edit.EditError) as caught:context.inspect(path,'run',output_format='unknown')
            self.assertEqual(caught.exception.code,'E_ARGUMENT')

    def test_invalid_unused_dependency_has_no_successful_cli_response(self):
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory), {**FILES, 'extra.vive':FILES['extra.vive'].replace('=> n', '=> missing')})
            for output_format in FORMATS:
                with self.subTest(output_format=output_format):
                    result=subprocess.run([sys.executable,str(ROOT/'surface/tools/context.py'),str(path),
                        '--entry','run','--format',output_format],text=True,capture_output=True)
                    self.assertEqual(result.returncode,2);self.assertEqual(result.stdout,'')
                    diagnostic=json.loads(result.stderr)['diagnostic']
                    self.assertEqual(Path(diagnostic['source']).name, 'extra.vive')
                    self.assertIn('missing', diagnostic['message'])

    def test_frame_dependencies_preserve_private_names_in_each_file(self):
        sources = {
            'entry.vive': ('import helper (plus)\nfn add(x:word) -> r:word => x + 3\n'
                           'fn go(x:word) -> r:word => add(plus(x)?)?\n'),
            'helper.vive': ('fn add(x:word) -> r:word => x + 1\n'
                            'pub fn plus(x:word) -> r:word => add(x)?\n'),
        }
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory), sources)
            result = context.inspect(path, 'go', dependencies=True)
            self.assertEqual(result['boundaries']['core_admission'], 'checked')
            functions = result['functions']
            self.assertEqual(functions['go']['calls'], ['add', 'helper.vive::plus'])
            self.assertEqual(functions['add']['body'], '=> x + 3')
            self.assertEqual(functions['helper.vive::add']['body'], '=> x + 1')
            self.assertEqual(context.inspect(path, 'plus')['entry'], 'helper.vive::plus')
            helper = context.inspect(path, 'helper.vive::add')
            self.assertEqual(helper['callers'], ['helper.vive::plus'])
            self.assertEqual(helper['revision'], result['revision'])
            self.assertEqual(context.inspect(path, 'go', output_format='source')['files'], sources)

    def test_standard_module_and_provider_keep_distinct_body_queries(self):
        with tempfile.TemporaryDirectory() as directory:
            def inspect(path, name, *options):
                output = subprocess.check_output([ROOT/'vive', 'context', path, '--entry', name, *options],
                                                 cwd=directory, stderr=subprocess.PIPE)
                return json.loads(output)['functions'][name]
            self.assertIn('lower_bound', inspect('std.search', 'binary_search')['calls'])
            self.assertIn('search_bound', inspect('std/search.vive', 'lower_bound')['calls'])
            with self.assertRaises(subprocess.CalledProcessError):
                inspect('./std/search.vive', 'lower_bound')
            with self.assertRaises(subprocess.CalledProcessError):
                inspect('std.search', 'binary_search', '--core-library', './std/search.vive')
            local = Path(directory)/'std/search.vive'
            local.parent.mkdir()
            local.write_text('module std.search\npub fn lower_bound(x:bool):bool => x\n')
            (Path(directory)/'shared.vive').hardlink_to(local)
            self.assertEqual(inspect('std.search', 'lower_bound')['success'], [['pos', 'word']])
            for spelling in ('std/search.vive', './std/search.vive'):
                self.assertEqual(inspect(spelling, 'lower_bound')['success'], [['', 'bool']])

    def test_visible_alias_selects_the_same_body_as_the_reported_callee(self):
        framed = {
            'entry.vive': 'import units as u\npub fn run(n:word) -> r:word => u.inc(n)?\n',
            'units.vive': 'pub fn inc(n:word) -> r:word => n + 1\n',
        }
        for files in (FILES, framed):
            with tempfile.TemporaryDirectory() as directory:
                path = write_files(Path(directory), files)
                caller = context.inspect(path, 'run', expand=['u.inc'])
                callee, = caller['functions']['run']['calls']
                selected = context.inspect(path, 'u.inc')
                self.assertEqual(selected['entry'], callee)
                self.assertEqual(selected['functions'][callee], caller['functions'][callee])
                self.assertEqual(selected['callers'], ['run'])
                if files is FILES:
                    self.assertEqual(caller['domains'], {'u.N': {'bounds': [0, 7]}})

    def test_typed_fill_grant_is_visible_through_an_alias(self):
        def query(grant):
            source = 'pub opaque record Box read n:word seed:word derive copy forget ' + grant + '\n'
            return request('api', path='bridge.vive', source='pub import keys (Box as Item)\n',
                           files={'keys.vive': source})

        empty = query('zero(seed:3)')
        self.assertEqual(empty['nominals'][0]['emptyValue'], {})
        self.assertEqual(empty, query('zero(seed:9)'))
        self.assertNotEqual(empty['fingerprint'], query('')['fingerprint'])
        raised = query('zero(n:17,seed:3)')
        self.assertEqual(raised['nominals'][0]['emptyValue'], {'n': '17'})
        self.assertNotEqual(raised['fingerprint'], empty['fingerprint'])

    def test_visible_types_follow_public_fields_and_stop_at_opaque_records(self):
        files = {
            'entry.vive': 'import units as u\npub fn read(hidden:u.Hidden, open:u.Open):word => u.view(hidden, open)?\n',
            'units.vive': ('domain Secret = 0..=4\npub domain Public = 10..=20\npub domain Packed = u16\n'
                           'pub opaque record Hidden token:Secret\npub record Open token:Public flags:Packed\n'
                           'pub fn view(hidden:Hidden, open:Open):word => word(open.token)\n'),
        }
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory), files)
            reply = context.inspect(path, 'read')
            api = request('api', path=path, entry='read')
            for view, module in ((reply, 'u'), (api, 'units')):
                public, packed = module + '.Public', module + '.Packed'
                self.assertEqual(view['domains'], {public: {'bounds': [10, 20]}, packed: {'storage': 'u16'}})
                hidden, visible = view['nominals']
                self.assertEqual((hidden['name'], hidden['constructible'], hidden['fields']),
                                 (module + '.Hidden', False, []))
                self.assertEqual([f['ty']['name'] for f in visible['fields']], [public, packed])
            (path.parent / 'units.vive').write_text(files['units.vive'].replace('token:Secret', 'other:word'))
            self.assertEqual(api, request('api', path=path, entry='read'))

    def test_erased_field_arguments_change_the_importers_arithmetic_width(self):
        provider = """type Tag<I> = word
type Width = Tag<u8>
pub record Row value:Width derive copy forget
pub fn row():Row => Row(7)
pub fn next<I:integer>(tag:Tag<I>, n:I):I => n +% 1
"""
        client = """pub import widths (row, next)
pub fn caller():word
  r := row()?
  return next(r.value, 255)?
"""
        fingerprints = []
        for ty, result in [('u8', 0), ('u16', 256)]:
            query = dict(path='entry.vive', source=client, files={'widths.vive': provider.replace('u8', ty)})
            self.assertEqual(request('run', entry='caller', **query)['observation']['result'], result)
            api = request('api', entry='row', **query)
            width = api['nominals'][0]['fieldTypes']['value']
            self.assertEqual(api['aliases'][width]['target'], f'widths.Tag<{ty}>')
            fingerprints.append(api['fingerprint'])
        self.assertNotEqual(*fingerprints)

    def test_code_values_share_a_label_with_a_type(self):
        client = 'pub import rates (Key as Price, Result)\npub fn cost():word => Price::Fee\n'
        fingerprints = []
        for fee in (17, 27):
            rates = f'pub variant Result = Paid | Due\npub type Key = Result\npub codes Key = Fee={fee}\n'
            query = dict(path='entry.vive', source=client, files={'rates.vive': rates})
            self.assertEqual(request('run', entry='cost', **query)['observation']['result'], fee)
            api = request('api', **query)
            self.assertEqual(api['codes'], {'Price': {'members': [{'name': 'Fee', 'value': fee}]}})
            fingerprints.append(api['fingerprint'])
        self.assertNotEqual(*fingerprints)

    def test_fingerprint_tracks_ordered_public_shapes_through_sealed_cases(self):
        types = """pub domain Wide = 0..=9007199254740993
pub record Pair left:Wide right:Wide derive copy forget
pub sealed variant Report = Empty | Value item:Pair derive copy forget
pub record Unused key:word
pub fn report():Report => Report.Empty()
"""
        client = 'pub import shapes as p (Wide, Pair as PublicPair, Report as PublicReport, Unused)\n'
        client += 'pub fn fetch():PublicReport => p.report()\n'
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory), {'entry.vive': client, 'shapes.vive': types})

            def query():
                return request('api', path=path, entry='fetch')

            api = query()
            pair, report = api['nominals']
            self.assertEqual([r['name'] for r in (pair, report)], ['PublicPair', 'PublicReport'])
            self.assertEqual(pair['fields'][0]['ty']['bounds'], [0, '9007199254740993'])
            self.assertFalse(report['constructible'])
            self.assertEqual(report['alternatives'][1]['payload'][0]['name'], 'PublicPair')
            self.assertIn('Unused', [r['name'] for r in request('api', path=path)['nominals']])
            path.write_text(client.replace('as p ', 'as q ').replace('p.report', 'q.report'))
            self.assertEqual(query(), api)
            for old, new in [('Empty | Value item:Pair', 'Value item:Pair | Empty'),
                             ('left:Wide right:Wide', 'right:Wide left:Wide')]:
                with self.subTest(old=old):
                    (path.parent / 'shapes.vive').write_text(types.replace(old, new))
                    self.assertNotEqual(query()['fingerprint'], api['fingerprint'])

    def test_named_constructor_changes_are_public_only_when_visible(self):
        source = """pub record Box key:word=9007199254740993 derive copy forget
pub variant Reply = Good left:word | No code:word=9 derive copy forget
pub opaque record Secret hidden:word=3
"""
        client = """pub import shapes (Box, Reply, Secret)
pub fn box():Box => Box()
pub fn reply():Reply => Reply.Good(7)
"""
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory), {'entry.vive': client, 'shapes.vive': source})
            provider = path.with_name('shapes.vive')
            api = request('api', path=path)
            box, reply, secret = api['nominals']
            self.assertEqual(box['fieldDefaults'], {'key': '9007199254740993'})
            self.assertEqual(reply['payloadNames'], {'Good': ['left'], 'No': ['code']})
            self.assertEqual(reply['fieldDefaults'], {'No.code': '9'})
            self.assertNotIn('fieldDefaults', secret)
            provider.write_text(source.replace('hidden:word=3', 'hidden:word=4'))
            self.assertEqual(request('api', path=path), api)
            provider.write_text(source.replace('9007199254740993', '8'))
            self.assertEqual(request('run', path=path, entry='box')['observation']['result'], {'key': 8})
            self.assertNotEqual(request('api', path=path)['fingerprint'], api['fingerprint'])
            provider.write_text(source.replace('left:word', 'head:word'))
            self.assertNotEqual(request('api', path=path)['fingerprint'], api['fingerprint'])
            changed, = context.inspect(path, 'reply')['nominals']
            self.assertEqual(changed['payloadNames']['Good'], ['head'])

    def test_record_selections_change_forwarded_inputs(self):
        provider = """pub opaque record Price read amount:word secret:word derive copy forget
pub record Row left:Price right:Price derive copy forget
pub fn row():Row => Row(Price(7, 1), Price(9, 2))
"""
        client = """pub import prices (Row, row)
fn charge(amount:word=5):word => amount
pub fn pay():word
  cfg := row()?
  return charge(..cfg)?
"""
        fingerprints = set()
        for child, field, expected in [('', '', 5), ('left', 'amount', 7),
                                       ('right', 'amount', 9), ('left', '*', 7)]:
            body = provider.replace(f'{child}:Price', f'{child}({field}):Price') if child else provider
            query = dict(path='entry.vive', source=client, files={'prices.vive': body})
            self.assertEqual(request('run', entry='pay', **query)['observation']['result'], expected)
            api = request('api', entry='row', **query)
            row = next(r for r in api['nominals'] if r['name'] == 'Row')
            self.assertEqual(row.get('selections', []), [[field, child]] if child else [])
            fingerprints.add(api['fingerprint'])
        self.assertEqual(len(fingerprints), 4)

    def test_comparison_projection_changes_imported_order(self):
        client = """pub import jobs (Job)
pub fn rank():word
  x := Job(7, 9)
  y := Job(9, 7)
  a := &x
  b := &y
  let result:word
  ref.cmp result a b
  return result
"""
        provider = 'pub record Job rank:word ticket:word derive copy forget'
        seen = set()
        for field, expected in [('rank', 0), ('ticket', 2)]:
            body = provider.replace(field + ':', 'order ' + field + ':')
            query = dict(path='entry.vive', source=client, files={'jobs.vive': body})
            self.assertEqual(request('run', entry='rank', **query)['observation']['result'], expected)
            api = request('api', **query)
            job, = api['nominals']
            self.assertEqual(job['order'], [field])
            seen.add(api['fingerprint'])
        self.assertEqual(len(seen), 2)

    def test_private_copy_requirement_follows_the_used_parameter(self):
        provider = 'pub resource Token value:word\npub opaque record Box<K,V> secret:K derive copy forget\n'
        client = 'pub import boxes (Box, Token)\npub fn keep(x:Box<word,Token>):Box<word,Token> => x\n'
        query = dict(path='entry.vive', source=client, files={'boxes.vive': provider})
        api = request('api', **query)
        box = next(row for row in api['nominals'] if row['name'] == 'Box')
        self.assertEqual(box['permissions']['copy'], ['K'])
        self.assertEqual(box['dropClobbersFP'], ['K'])
        self.assertEqual(box['permissions']['layout'], ['K'])
        query['files']['boxes.vive'] = provider.replace('secret:K', 'secret:V')
        with self.assertRaisesRegex(context.Diagnostic, 'does not permit copying'):
            request('api', **query)

    def test_selected_alias_includes_accessible_packet_projections(self):
        wire = """packed P key:u16le item:u8[9007199254740993]
pub type Words = bytes<P>
pub bytefields Header 3 tail:u16be@1
"""
        client = 'pub import wire as w (Words, Header)\npub fn key(xs:Words):word => word(xs.key[0])\n'
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory), {'entry.vive': client, 'wire.vive': wire})
            layout = path.with_name('wire.vive')
            first = request('api', path=path, entry='key')
            packet, = first['packets']
            self.assertEqual(first['aliases']['Words']['resolved']['kind'], f'bytes<{packet}>')
            self.assertEqual(first['packets'][packet]['item']['offsetBytes'], '9007199254740993')
            self.assertNotIn('byteLayouts', first)
            header, = request('api', path=path)['byteLayouts']
            self.assertEqual(header['fields'][0]['offsetBytes'], 1)
            call = dict(path=path, entry='key', inputs=['hex:0102'])
            self.assertEqual(request('run', **call)['observation']['result'], 513)
            layout.write_text(wire.replace('u16le', 'u16be'))
            self.assertNotEqual(request('api', path=path, entry='key')['fingerprint'], first['fingerprint'])
            self.assertEqual(request('run', **call)['observation']['result'], 258)
            layout.write_text('pub ' + wire)
            visible = request('api', path=path, entry='key')
            self.assertIn('w.P', visible['packets'])
            self.assertEqual(visible['aliases']['Words']['resolved']['kind'], 'bytes<w.P>')
            self.assertEqual(context.inspect(path, 'key')['aliases'], visible['aliases'])

    def test_raw_vacancy_spellings_publish_the_same_frame(self):
        def api(place):
            source = (f'pub proc bump in x:word {place} ok x:word y:word err -\n'
                      '  add y x 7\n  return ok\nend\n')
            return request('api', path='bump.vive', source=source)

        vacant = api('y')
        self.assertEqual(api('y:vacant'), vacant)
        self.assertEqual(api('y?:vacant'), vacant)
        self.assertNotEqual(api('y?:word')['fingerprint'], vacant['fingerprint'])

    def test_reexport_keeps_types_declared_only_on_frame_exits(self):
        model = """type Value = word
type Fault = word
type Box<A> = A
pub signature Generic<Value>(out) ok(out:Box<Value>) err(=)
pub signature Load(out, code) ok(out:Value) err(code:Fault)
pub proc load:Load
  code = Fault(17)
  fail
pub family Loader name
  pub proc name(out, code) ok(out:Value) err(code:Fault)
    code = Fault(17)
    fail
pub family Raw name
  pub proc name in out fault:Fault ok = out:Value err =
    return err
  end
"""
        def query(name, text):
            return request('api', path='root.vive', source=f'pub import model ({name})',
                           files={'model.vive': text})

        generic = query('Generic', model)
        self.assertEqual(generic['templates']['..Generic']['frame']['ok'], ['out:model.Box<Value>'])
        self.assertEqual(query('Generic', model.replace('Value = word', 'Value = u8')), generic)
        for name in ('Load', 'load', 'Loader', 'Raw'):
            first = query(name, model)
            for role in ('Value', 'Fault'):
                changed = query(name, model.replace(f'{role} = word', f'{role} = u8'))
                self.assertNotEqual(changed['fingerprint'], first['fingerprint'])

    def test_family_distinguishes_rebound_imports_with_the_same_inventory(self):
        files = {name + ".vive": f"pub type Lane = {ty}\npub frame State n:{ty}\n"
                 for name, ty in (("first", "u8"), ("second", "u16"))}

        def review(a, b, left, right):
            files["owner.vive"] = f"""import first (Lane as {a}, State as {left})
import second (Lane as {b}, State as {right})
pub family Build name
  pub proc name in x:A y:B %L %R ok = err =
    return ok
  end
"""
            return request("api", path="root.vive", source="pub import owner (Build)", files=files)

        original = review("A", "B", "L", "R")
        for changed in (review("B", "A", "L", "R"), review("A", "B", "R", "L")):
            self.assertEqual(changed["frames"], original["frames"])
            self.assertEqual(changed["aliases"], original["aliases"])
            self.assertNotEqual(changed["fingerprint"], original["fingerprint"])

    def test_family_reviews_the_names_available_to_a_suffix(self):
        files = {"lib.vive": "pub type Lane = u8\npub frame State n:u8\n"}

        def review(slot, scalar, frame):
            files["owner.vive"] = f"""import lib (Lane as Tag{scalar}, State as Tag{frame})
pub family Build name suffix
  pub proc name in {slot} ok = err =
    return ok
  end
"""
            return request("api", path="root.vive", source="pub import owner (Build)", files=files)

        for slot in ("x:Tag{suffix}", "%Tag{suffix}"):
            original = review(slot, "Input", "Group")
            for group, changed in [(False, review(slot, "Other", "Group")),
                                   (True, review(slot, "Input", "Other"))]:
                if group == slot.startswith("%"):
                    self.assertNotEqual(changed["fingerprint"], original["fingerprint"])
                else:
                    self.assertEqual(changed, original)

    def test_generated_layouts_shadow_only_in_the_scope_that_provides_them(self):
        local = "    frame State count:word\n"
        one = "  static if i == 0\n" + local
        both = one + "  static else\n" + local
        fixed = "  static test := 0\n  static if test == 0\n" + local
        choice = "  static for field in Rows{i}\n    frame Field{field} count:word\n"
        counted = """  static last := 2
  static for p, i in 1..=last
    frame Slot{i} count:word
    frame Slot{p}{i} count:word
"""
        for rows, slot, lexical in [(one, "State", {"owner.State"}),
                                    (both, "State", set()),
                                    (both, "S", {"owner.State"}),
                                    (fixed, "State", set()),
                                    (choice, "Fieldleft", {"owner.Fieldleft"}),
                                    (counted, "Slot{i}", {"owner.Slot3"})]:
            owner = """frame State count:u8
frame Slot2 count:u16
frame Slot12 count:u8
frame Slot3 count:u32
record RowsA left:word derive copy forget
record RowsB right:word derive copy forget
frame Fieldleft count:u8
pub family Build(name, i, S=State)
""" + rows + f"  pub proc name(%{slot}) ok(=) err(=)\n    return\n"
            api = request("api", path="entry.vive", source="pub import owner (Build)",
                          files={"owner.vive": owner})
            self.assertEqual(set(api.get("frames", {})), lexical)

    def test_selected_keywords_keep_field_and_slot_dependencies(self):
        owner = """type Lane = u8
type Wide = u32
codes ColorsA = red blue
frame Body local:word
frame Other remote:u16
pub family Build name suffix rest verb visible enter hint key
  places: Wide
  pub rec{rest} Packet derive copy forget
    ..Colors{key}:Lane
    tag
  static for kind in [frame]
    kind Body local:Lane
  pub verb Bytes u8
    7
  static verb Sizes
    3
  static for size in Sizes
    visible pr{suffix} name c{hint} {enter} %Body %Other buf:u8[size] ok = err =
      return ok
    end
"""

        api = review_build(owner)
        packet, _, _ = owner.partition("  static for kind")
        self.assertEqual(set(review_build(packet)["aliases"]), {"owner.Lane", "owner.Wide"})
        self.assertEqual(set(api["frames"]), {"owner.Other"})
        for old, new in [("    tag", "    id"), ("red blue", "blue red"),
                         ("    3", "    4"), ("    7", "    6")]:
            self.assertNotEqual(api["fingerprint"], review_build(owner.replace(old, new))["fingerprint"])

        # With operand "codes", State in x:State comes from the provider.
        roles = """type Size = u64
type State = u8
pub family Build(name, type)
  pub type State = Size
  pub proc name(x:State) ok(=) err(=)
    return
"""
        self.assertEqual(set(review_build(roles)["aliases"]), {"owner.Size", "owner.State"})

        worker = """pub family Build name flag kind x count
  places: word
  flag kind name x
    count := 1
    return
"""
        self.assertEqual(review_build(worker), review_build(worker.replace("count := 1", "count := 2")))

        slots = """type Box<T> = T
type Lane = u8
pub family Build kind leave
  static for (enter, success, failed) in [(in, ok, err)]
    pub kind worker enter item:Box<Lane> success = failed =
      leave ok  # item:Box<Lane> stays in its slot
    end
"""
        self.assertEqual(set(review_build(slots)["aliases"]), {"owner.Box", "owner.Lane"})
        self.assertEqual(review_build(slots), review_build(slots.replace("leave ok", "leave err")))

    def test_selected_heading_reads_its_place_default(self):
        def changes(heading, setting="places: ", values=("u8", "u16")):
            def read(value):
                owner = f"pub family Build name kind slot\n  {setting}{value}\n  pub kind name{heading}\n"
                return review_build(owner)["fingerprint"]
            return read(values[0]) != read(values[1])

        self.assertFalse(changes("(x:word):word => x"))
        self.assertTrue(changes("(x:word) => 0"))
        for setting in ("signature edit: x:", "signature {slot}: x:"):
            self.assertFalse(changes("(x:word):word => x", setting))
            self.assertTrue(changes("(x):word => word(x)", setting))
        self.assertFalse(changes("(item) ok(=) err(=)\n    return"))
        out = " cold(item?) -> item\n    item = 0\n    return"
        self.assertTrue(changes(out))
        self.assertFalse(changes(out.replace("item?", "item?:word")))
        self.assertTrue(changes(" x:word {slot}\n    return"))
        # A caller choosing fn makes derive, copy and forget three untyped inputs.
        self.assertTrue(changes(" x:word derive copy forget"))
        self.assertTrue(changes("(x:u8):u8 => x + 1", "signature: x:u16\n  arithmetic ",
                                ("checked", "wrapping")))

    def test_selected_default_reads_a_fixed_array_count(self):
        owner = """codes Colors = Red Blue
pub family Build cmd
  {cmd}: word[Colors::*.len]
  pub fn worker(x) -> n:word => 0
"""
        grouped = owner.replace("{cmd}: word", "pl{cmd} y x:word")
        for source in (owner, grouped):
            api = review_build(source)
            self.assertEqual(api["templates"]["Build"]["constants"]["Colors::*.len"], 2)

    def test_selected_place_type_keeps_its_lexical_arguments(self):
        owner = """type Lane = u8
type Row<T> = T
pub family Build setting form
  {setting}: Row<Lane>
  pub form worker(x) -> n:word => word(x)
"""
        named = owner.replace("{setting}: Row<Lane>", "{setting}: x:Row<Lane>")
        closed = owner.replace("{setting}: Row<Lane>\n  pub",
                               "static for cmd in [places]\n    cmd y x:Row<Lane>\n    pub")
        quoted = named.replace("setting form", "Lane").replace("pub form", "pub fn")
        quoted = quoted.replace("{setting}: x:Row<Lane>", "signature: x:Row<`Lane`>")
        nested = "type Outer = u32\n" + owner.replace(
            "  {setting}: Row<Lane>\n  pub", "  places: Outer\n  namespace\n    {setting}: Row<Lane>\n    pub")
        # Only the inherited input takes the supplied ref constructor.
        mixed = owner.replace("setting form", "ref=Row").replace("{setting}: Row", "places: ref")
        mixed = mixed.replace("pub form worker(x)", "pub fn worker(x,y:&Lane)")
        spaced = owner.replace("  {setting}: Row<Lane>\n", "").replace(
            "worker(x)", "worker(a:Row<word> x:Lane b:word)")
        modified = spaced.replace("worker(", "worker [{setting}](")
        for source in (owner, named, closed, quoted, nested, mixed, spaced, modified):
            api = review_build(source)
            self.assertEqual(set(api["aliases"]), {"owner.Lane", "owner.Row"})

    def test_catalog_cells_and_array_sizes_use_their_own_scope(self):
        owner = """codes Pick2 = Size=6
codes Pick3 = Size=8 Fee=6
codes Prices = Free=2 Fee=5
pub family Build name index verb suffix
  static for (tag, width) in [(A,u8)]
    pub static verb Book
      c{suffix} fee{tag}:{width}<Prices>=Free
      static for member in [Fee]
        Item feeA: member
  codes Prices = Fee=3
  static for n in 1..=2
    codes Pick{n} = Size=3
  pub proc name(x:u8[Pick{index}::Size], y:u8[Book::Item.feeA]) ok(=) err(=)
    return
pub family Choose label tag option query key marker
  pub static codes Offer option query read key columns marker columns:bytes {label}A:u8<Prices>=Free {label}B:u8<Pick3>=Size
    Item "x" fee{tag}:Fee
  pub proc other(x:u8[Offer::Item.feeA], y:u8[Offer::Item.feeB]) ok(=) err(=)
    return
"""
        api = request("api", path="entry.vive", source="pub import owner (Build, Choose)",
                      files={"owner.vive": owner})
        self.assertEqual(api["templates"]["Build"]["constants"], {"Pick3::Size": 8, "Prices::Fee": 5})
        self.assertEqual(api["templates"]["Choose"]["constants"],
                         {"Prices::Free": 2, "Prices::Fee": 5, "Pick3::Size": 8, "Pick3::Fee": 6})

    def test_catalog_prefix_can_also_supply_the_first_column(self):
        owner = """codes A = First=2 Paid=3
codes B = Free=4 Paid=5
pub family Keyed option
  pub static codes Book lookup read option key columns key:bytes cost:u8
    Item "x" B::Paid
  codes A = First=9
  pub static codes Tier columns n:u8=A::First
    static for row in [One]
      row
pub family Build prefix label
  pub static codes Book prefix {label} a:u8<A> b:u8<B>=Free key:bytes
    static for name in [Item]
      name First Paid "x"
  pub proc worker(x:u8[Book::Item.a], y:u8[Book::Item.b]) ok(=) err(=)
    return
"""
        # Both "c columns" and "columns extra" accept the same row.
        api = request("api", path="entry.vive", source="pub import owner (Build, Keyed)",
                      files={"owner.vive": owner})
        self.assertEqual(api["templates"]["Keyed"]["constants"], {"B::Paid": 5})
        self.assertEqual(api["templates"]["Build"]["constants"],
                         {"A::First": 2, "A::Paid": 3, "B::Free": 4, "B::Paid": 5})

    def test_local_worker_reads_provider_types_through_fragment_syntax(self):
        source = '''type Lane = u8
signature Add(x:Lane):Lane
fragment Run(place dst, syntax bind, syntax worker, syntax arrow) local f
  f bind worker arrow x +% 1
  dst = word(f(255)?)
pub fragment Build(place dst, syntax bind, syntax arrow, syntax Group=Add, syntax impl=fn:Group)
  expand Run(dst,bind,impl,arrow)
'''
        direct = source.replace('worker arrow', 'worker(x:Lane):Lane arrow').replace('fn:Group', 'fn')
        assembled = source.replace('Group=Add, syntax impl=fn:Group', 'tail=n, syntax T=Lane, syntax impl=f{tail}(x:T):T')
        for owner in (source, direct, assembled):
            api = review_build(owner)
            self.assertNotEqual(review_build(owner.replace('u8', 'u16'))['fingerprint'], api['fingerprint'])
            self.assertEqual(review_build(owner.replace('x +% 1', 'x +% 2')), api)

    def test_stored_worker_inherits_the_selected_private_method(self):
        source = '''type Lane = u8
interface Read_A
  fn get(self:&Self,x:word):word
interface Read_B
  fn get(self:&Self,x:Lane):Lane
pub fragment Build(place dst, syntax bind, syntax tag=A) local f
  using f:Read_{tag} bind fn => x +% 1
  dst = word(f.get(255)?)
'''
        api = review_build(source)
        methods = api['templates']['Build']['methods']
        self.assertEqual([m['parameters'][1]['type'] for m in methods], ['word', 'owner.Lane'])
        named = source.replace('tag=A)', 'tag=A, syntax method=:Read_{tag})').replace('f:Read_{tag}', 'f method')
        self.assertEqual(review_build(named)['templates']['Build']['methods'], methods)
        self.assertNotEqual(review_build(source.replace('u8', 'u16'))['fingerprint'], api['fingerprint'])
        self.assertEqual(review_build(source.replace('x +% 1', 'x +% 2')), api)

        for helper in (source, named):
            fixed = helper.replace('pub fragment Build', 'fragment Run') + """pub fragment Build(place dst, syntax bind)
  expand Run(dst, bind, A)
"""
            offer = review_build(fixed)
            self.assertEqual(offer['templates']['Build']['methods'], methods[:1])
            self.assertEqual(review_build(fixed.replace('u8', 'u16')), offer)
            row = fixed.replace('tag=A', 'key=A, syntax tag=key')
            row = row.replace('  using f', '  static for key in [B]\n    using f').replace('  dst =', '    dst =')
            expected = methods[1:] if helper == source else methods[:1]
            self.assertEqual(review_build(row)['templates']['Build']['methods'], expected)
            protected = row.replace('tag=key', 'tag={key}')
            self.assertEqual(review_build(protected)['templates']['Build']['methods'], methods[:1])
            if helper == source:
                exported = row.split("pub fragment Build")[0].replace("fragment Run", "pub fragment Build")
                self.assertEqual(review_build(exported)['templates']['Build']['methods'], methods)
                whole = row.replace('f:Read_{tag}', 'f:tag').replace('[B]', '[Read_B]')
                whole = whole.replace('bind, A)', 'bind, Read_A)')
                self.assertEqual(review_build(whole)['templates']['Build']['methods'], methods[1:])
            quoted = fixed.replace('bind, A)', 'bind, `B`)')
            selection = review_build(quoted)
            self.assertEqual(selection['templates']['Build']['methods'], methods[1:])
            self.assertNotEqual(review_build(quoted.replace('u8', 'u16'))['fingerprint'],
                                selection['fingerprint'])

        supplied = named.replace('Build(', 'Run(').replace(':Read_{tag}', ':{tag}')
        client = """import owner (Run)
interface Read_B
  fn get(self:&Self,x:word):word
pub fragment Build(place dst)
  expand Run(dst, :=, Read_B)
"""
        method, = request("api", path="entry.vive", source=client,
                          files={"owner.vive": supplied})["templates"]["Build"]["methods"]
        self.assertEqual(method["parameters"][1]["type"], "word")

    def test_generated_call_keeps_provider_and_caller_frames_distinct(self):
        owner = """type Hidden = u8
frame State value:Hidden
pub family Pair name marker T
  pub proc name(item:T, %State, %marker) ok(=) err(=)
    return
"""
        buyer = """import owner (Pair)
frame State value:word
pub record Key n:word
instantiate Pair Key_both State Key
"""
        for export in ("Key_both", "Key"):
            api = request("api", path="root.vive", source=f"pub import buyer ({export})",
                          files={"owner.vive": owner, "buyer.vive": buyer})
            self.assertEqual(api["frames"]["owner.State"]["slots"], ["owner.Hidden"])
            self.assertEqual(api["aliases"]["owner.Hidden"]["resolved"]["kind"], "u8")
            self.assertEqual(api["frames"]["buyer.State"]["slots"], ["word"])

    def test_module_identity_keeps_positional_input_order(self):
        both = 'pub fn difference(x y:word):word => x - y\n'
        one = 'pub fn next(x:word):word => x + 1\n'

        def api(source):
            return request('api', path='arithmetic.vive', source=source)

        ordered = api(both + one)
        self.assertEqual(api(one + both), ordered)
        swapped = api(one + both.replace('x y:', 'y x:'))
        self.assertNotEqual(swapped['fingerprint'], ordered['fingerprint'])

    def test_generic_alias_target_and_parameter_scope_affect_only_selected_frames(self):
        src = """pub type T = u16
pub type Row<A> = A[2]
pub fn f<T>(x:Row<T>):word => 0
pub fn g(x:Row<T>):word => 0
"""

        def query(entry, text):
            return request('api', path='aliases.vive', source=text, entry=entry)

        generic = query('f', src)
        self.assertEqual(list(generic['aliases']), ['Row'])
        self.assertEqual(generic['aliases']['Row']['params'], ['A'])
        wider = src.replace('u16', 'u32')
        self.assertEqual(query('f', wider), generic)
        self.assertNotEqual(query('g', wider)['fingerprint'], query('g', src)['fingerprint'])
        self.assertNotEqual(query('f', src.replace('[2]', '[3]'))['fingerprint'], generic['fingerprint'])

    def test_parallel_call_reports_logical_ownership_and_both_exits(self):
        result = context.inspect(ROOT/'core/std/tests/sync/results.vive', 'outcomes', expand=['arm'])
        self.assertEqual(result['functions']['outcomes']['calls'], ['arm'])
        arm = result['functions']['arm']
        self.assertEqual(arm['parameters'][0], ['job', 'Job', 'take'])
        self.assertEqual(arm['success'], [['ok', 'Accepted']])
        self.assertEqual(arm['failure'], [['error', 'Rejected']])

    def test_generated_workers_share_the_unexpanded_family(self):
        path = ROOT/'core/std/bit_count.vive'
        selected = context.inspect(path, 'bits_count_ones', expand=['bits_count_ones32'])
        key, = selected['families']
        for worker in ('bits_count_ones', 'bits_count_ones32'):
            self.assertEqual(selected['functions'][worker]['family'], key)
        family = selected['families'][key]
        self.assertEqual(family['name'], 'BitCount')
        expected = path.read_text().split('instantiate BitCount', 1)[0]
        self.assertEqual(family['declaration'], expected[expected.index('pub family BitCount'):])

    def test_generated_workers_keep_multiline_static_rows(self):
        table = ('static for op amount in [\n  add_one 1,\n  add_two 2\n]\n'
                 '  fn op x -> y\n    return x +% amount\n')
        with tempfile.TemporaryDirectory() as folder:
            path = write_files(Path(folder), {'entry.vive': 'places: word\n' + table + 'fn id x -> y => x\n'})
            result = context.inspect(path, 'add_one', expand=['add_two'])
        key, = result['families']
        self.assertEqual({row['family'] for row in result['functions'].values()}, {key})
        self.assertEqual(result['families'][key]['declaration'], table)

    def test_indirect_method_contract_does_not_promise_an_expandable_body(self):
        path = ROOT/'core/std/accumulate.vive'
        result = context.inspect(path, 'accumulate_bytes')
        target, = result['functions']['accumulate_bytes']['calls']
        row = result['functions'][target]
        self.assertEqual((row['interface'], row['method']), ('Accumulate', 'push'))
        self.assertEqual(row['body'], context.inspect(path, target)['functions'][target]['body'])

    def test_frame_nominals_use_caller_aliases_and_keep_the_lender(self):
        path = ROOT/'core/tests/integration/typed_modules/reader.vive'
        signature, = request('signature', path=path, entry='db.read_hit')['signatures']
        types = [p['type'] for p in signature['parameters']]
        self.assertEqual(types, ['&db.Index<T>', 'db.Hit<T>@map'])
        selected = context.inspect(path, 'db.read_hit')
        row = selected['functions'][selected['entry']]
        self.assertEqual([p[1] for p in row['parameters']], types)
        self.assertEqual(row['success'][0], ['value', '&T@map'])

    def test_dependencies_cross_value_and_place_calls_in_both_directions(self):
        path = ROOT/'core/tests/integration/typed_modules/mixed.vive'
        result = context.inspect(path, 'test', dependencies=True)
        self.assertEqual(result['omitted_functions'], 0)
        self.assertEqual(result['functions']['test']['calls'], ['round'])
        value = result['functions']['round']
        self.assertEqual((value['success'], value['calls']), ([['', 'Temp']], ['next']))
        self.assertEqual(result['domains']['Temp']['bounds'], [0, 9])
        self.assertIn('x +% 1', result['functions']['next']['body'])
        selected = context.inspect(path, 'round')
        self.assertEqual(selected['callers'], ['test'])
        self.assertEqual(selected['functions']['round'], value)
        self.assertEqual(selected['boundaries']['core_admission'], 'checked')
        self.assertEqual(selected['revision'], result['revision'])

    def test_value_selection_still_checks_frame_bodies(self):
        with tempfile.TemporaryDirectory() as directory:
            source = ("pub domain N = 0..=7\npub fn value(n:N):N => n\n"
                      "pub fn copy_word(x:word) -> y:word\n  y = x\n")
            path = write_files(Path(directory), {'entry.vive': source})
            selected = context.inspect(path, 'value')
            self.assertEqual(selected['functions']['value']['body'], '=> n')
            path.write_text(source.replace('y = x', 'y = missing'))
            with self.assertRaisesRegex((RuntimeError, context.Diagnostic), 'missing'):
                context.inspect(path, 'value', output_format='source')

    def test_private_dependency_edit_binds_revision_without_changing_api(self):
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory))
            api, original = public_call(path)
            before={kind:context.inspect(path,'run',output_format=kind) for kind in FORMATS}
            dependency = path.parent / 'units.vive'
            dependency.write_text(FILES['units.vive'].replace('word(n) + 1', 'word(n) + 2'))
            changed_api, changed = public_call(path)
            self.assertEqual(changed_api, api)
            self.assertNotEqual(changed, original)
            for kind in FORMATS:
                self.assertNotEqual(context.inspect(path,'run',output_format=kind)['revision'],before[kind]['revision'])
            self.assertEqual(context.inspect(path,'run',output_format='source')['files']['units.vive'],dependency.read_text())

    def test_source_includes_the_selected_provider_closure(self):
        root = ROOT / 'surface/tests/editing/provider-snapshot/fixtures'
        library = ProviderSource(root / 'provider.vive')
        result = context.inspect(root / 'client.vive', 'choose', library=library, output_format='source')
        files = result['files']
        self.assertEqual(set(files), {'client.vive', 'provider.vive', 'number.vive', 'unused.vive'})
        self.assertIn('compiler and libraries unbound', result['boundaries']['revision'])
        self.assertEqual(result['boundaries']['core_admission'], 'checked')
        with tempfile.TemporaryDirectory() as directory:
            copy = Path(directory)
            write_files(copy, files)
            replay = context.inspect(copy / 'client.vive', 'choose', library=ProviderSource(copy / 'provider.vive'))
            self.assertEqual(replay['functions']['choose']['parameters'], [['seed', 'Seed', 'read']])

    def test_cli_exact_unicode_snapshot_and_read_only_operation(self):
        with tempfile.TemporaryDirectory() as directory:
            path=write_files(Path(directory));before={name:(path.parent/name).stat().st_mtime_ns for name in FILES}
            for kind in FORMATS:
                run=subprocess.run([str(ROOT/'vive'), 'context', str(path),
                    '--entry','run','--dependencies','--format',kind],text=True,capture_output=True,check=True)
                self.assertEqual(json.loads(run.stdout),context.inspect(path,'run',dependencies=True,output_format=kind))
            self.assertEqual(before,{name:(path.parent/name).stat().st_mtime_ns for name in FILES})
            self.assertEqual(context.inspect(path,'run',output_format='source')['files']['extra.vive'],FILES['extra.vive'])


if __name__=='__main__':unittest.main()
