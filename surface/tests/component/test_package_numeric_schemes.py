"""Specialize required public definitions with provider source offline."""
from contextlib import contextmanager
import ctypes as c
import json
import shutil

from surface.tests.fixtures.packages import ROOT, PackageCase, workspace
from surface.tests.numeric.exports import Word

PACKET = ROOT / 'surface/tests/inference/package-numeric-schemes'
CONTROLS = PACKET / 'controls'
HISTORIES = json.loads((PACKET / 'EXPECTED.json').read_text())['ordinary_histories']


class PackageNumericSchemes(PackageCase):
    @contextmanager
    def offline(self, root, name='library', archive='scheme-library.vpkg', *, body=None):
        package = root / name
        options = ['--body', body] if body else []
        self.invoke(root, 'pack', package, '--no-summaries', *options, '-o', root / archive)
        hidden = package.rename(root / (name + '-offline'))
        try:
            yield
        finally:
            hidden.rename(package)

    def library(self, root, name, phase):
        target = root / f'{name}-{phase}.so'
        self.invoke(root, 'build', root / name, '-o', target)
        return c.CDLL(str(target))

    def check_native(self, lib, role, inputs, expected):
        call = getattr(lib, 'vive_' + role + '_scheme')
        call.restype = c.c_bool
        slots = (Word * 3)(13, 987654321, 71)
        ok = call(*map(Word, inputs), c.byref(slots, c.sizeof(Word)))
        self.assertEqual(ok, bool(expected))
        self.assertEqual(list(slots), [13, expected[0] if expected else 987654321, 71])

    def test_archive_replacement_invalidates_both_callers(self):
        with workspace(PACKET, 'library', 'client_count', 'client_byte', 'joint') as root:
            maximum = PACKET / 'library/source.vive'
            minimum = CONTROLS / 'library-min.vive'
            for phase, provider in enumerate((maximum, minimum, maximum)):
                shutil.copyfile(provider, root / 'library/source.vive')
                with self.offline(root):
                    libraries = {kind: self.library(root, 'client_' + kind, phase) for kind in ('count', 'byte')}
                    for row in HISTORIES[:-1]:
                        with self.subTest(phase=phase, case=row['id']):
                            owner, entry = row['entry'].split('.', 1)
                            kind = owner.removesuffix('_client')
                            role = 'private' if entry.endswith('_private') else kind
                            words = row.get('min_words', []) if provider == minimum else row['words']
                            self.check_native(libraries[kind], role, row['inputs'], words)
                            run = self.invoke(root, 'run', root / ('client_' + kind), '--entry', entry,
                                              '--inputs', json.dumps(row['inputs']), expected=0 if words else 1)
                            if words:
                                self.assertEqual(run, {'status': 'ok', 'result': words[0]})
                            else:
                                self.assertIn('S_INPUT', run)
                    if phase == 0:
                        with self.offline(root, 'client_count', 'count-client.vpkg'):
                            with self.offline(root, 'client_byte', 'byte-client.vpkg'):
                                joint = self.library(root, 'joint', phase)
                                self.check_native(joint, 'joint', [], HISTORIES[-1]['words'])

    def test_private_names_and_distinct_nominals_stay_separate(self):
        row = json.loads((PACKET / 'VISIBILITY.json').read_text())
        with workspace(PACKET, 'library', 'client_count') as root:
            client, library = root / 'client_count', root / 'library'
            source = client / 'source.vive'
            with self.offline(root):
                shutil.copyfile(CONTROLS / 'mixed-nominals.vive', source)
                error = self.invoke(root, 'check', client, expected=1)
                self.assertRegex(error, r"matches both '.*Count' and 'Other'")
            shutil.copyfile(CONTROLS / 'private-scheme.vive', library / 'source.vive')
            with self.offline(root, body='*'):
                text = (PACKET / 'client_count/source.vive').read_text()
                source.write_text(text.partition('pub fn run_private')[0].replace(
                    'e.maximum(a, b)?', 'Count(e.used(e.N(a), e.N(b))?)'))
                actual = self.invoke(root, 'run', client, '--entry', 'client.run',
                                     '--inputs', json.dumps(row['inputs']))
                self.assertEqual(actual, row['expected_control'])
                source.write_text(text)
                self.assertIn('maximum', self.invoke(root, 'check', client, expected=row['candidate_exit']))

    def test_fragment_constants_keep_provider_and_argument_types(self):
        with workspace(PACKET, 'library', 'client_byte') as root:
            (root / 'library/source.vive').write_text("""module extrema
domain Ticket = i8
type Id<T> = T
pub fragment Compute(place dst, syntax T)
  static chip := max(Ticket(Ticket.min) -% 1, Ticket(0))
  static count := Id<T>(255) +% 1
  static raw := Id<T>.from_bits(131071)
  guard raw.high == 255
  guard Id<T>.from_bits(131071).bits == raw.bits
  guard word.from_bits(-1) == word.max
  guard chip in [Ticket(126), Ticket(-128) -% 1]
  guard Ticket.max == 127
  guard Id<T>.max == 65535
  dst = word(chip) + word(count)
""")
            client = root / 'client_byte'
            (client / 'source.vive').write_text("""module client
import scheme_library.extrema as e
domain Ticket = u16
type max = u32
pub fn run():word
  let result:word
  expand e.Compute(result, Ticket)
  return result
""")
            with self.offline(root):
                row = self.invoke(root, 'run', client, '--entry', 'client.run')
                self.assertEqual(row, {'status': 'ok', 'result': 383})
                self.check_native(self.library(root, 'client_byte', 0), 'byte', [], [383])

    def test_caller_result_determines_zero_argument_instance(self):
        row = json.loads((PACKET / 'ZERO.json').read_text())
        with workspace(PACKET, 'library', 'client_byte') as root:
            (root / 'library/source.vive').write_text('module extrema\npub fn zero<T:integer>():T => 0\n')
            client = root / 'client_byte'
            (client / 'source.vive').write_text('module client\nimport scheme_library.extrema as e\n'
                                                'pub domain N = 0..=9\npub fn run():N => e.zero()?\n')
            with self.offline(root):
                self.assertEqual(self.invoke(root, 'run', client, '--entry', 'client.run'), row['expected'])

    def test_archive_uses_the_concrete_range_and_representation(self):
        widest = str(2**64 - 1)
        programs = [
            ('T(lane.add(word(a), word(b), 8))', 'word', [255, 255], 254),
            ('a +% b', 'u8', [255, 255], 254),
            ('if a < b then b else a', 'i8', [-3, 4], 4),
            ('if a < b then b else a', 'word', [widest, 1], widest),
            ('T.max', 'Byte', [3, 5], 255),
            ('T(Small.max)', 'Byte', [3, 5], 4),
        ]
        with workspace(PACKET, 'library', 'client_byte') as root:
            client = root / 'client_byte'
            source = (client / 'source.vive').read_text()
            for body, ty, args, value in programs:
                with self.subTest(body=body, ty=ty):
                    (root / 'library/source.vive').write_text('module extrema\ndomain Small = 0..=4\n'
                        'pub fn maximum<T:integer>(a b:T):T => ' + body + '\n')
                    (client / 'source.vive').write_text(source.replace('b:Byte):Byte', f'b:{ty}):{ty}'))
                    with self.offline(root):
                        row = self.invoke(root, 'run', client, '--entry', 'client.run', '--inputs', json.dumps(args))
                        self.assertEqual(row, {'status': 'ok', 'result': value})

    def test_masked_shift_requires_a_width_only_for_the_data(self):
        with workspace(PACKET, 'library', 'client_byte') as root:
            (root / 'library/source.vive').write_text(
                'module extrema\npub fn shift<T:integer,K:integer>(x:T, k:K):T => x <<% k\n')
            client = root / 'client_byte'
            (client / 'source.vive').write_text('module client\nimport scheme_library.extrema as e\n'
                'pub domain Count = -1..=256\npub fn run(x:u8, k:Count):u8 => e.shift(x, k)?\n')
            with self.offline(root):
                row = self.invoke(root, 'run', client, '--entry', 'client.run', '--inputs', '[3,-1]')
                self.assertEqual(row, {'status': 'ok', 'result': 128})

    def test_definition_is_checked_without_a_caller(self):
        with workspace(PACKET, 'library') as root:
            library = root / 'library'
            for name in ('non-all-T', 'with-effect'):
                shutil.copyfile(CONTROLS / (name + '.vive'), library / 'source.vive')
                self.invoke(root, 'check', library)
            shutil.copyfile(CONTROLS / 'free-helper.vive', library / 'source.vive')
            self.assertIn('unavailable', self.invoke(root, 'check', library, expected=1))

    def test_fixed_width_promise_and_concrete_literal_demand(self):
        with workspace(PACKET, 'library', 'client_count', 'client_byte') as root:
            library = root / 'library'
            source = library / 'source.vive'
            header = 'module extrema\npub fn maximum<T:integer>(a b:T):T => '
            source.write_text(header + 'a +% b\n')
            contract = self.invoke(root, 'contract', library)
            (library / 'api.json').write_text(json.dumps(contract))
            manifest = library / 'vive.toml'
            manifest.write_text(manifest.read_text().replace('[package]', '[package]\ncontract = "api.json"'))

            # Every full integer width admits 42. Count, which stops at 9, cannot store it.
            source.write_text(header + '42\n')
            with self.offline(root):
                run = self.invoke(root, 'run', root / 'client_byte', '--entry', 'client.run', '--inputs', '[3,5]')
                self.assertEqual(run, {'status': 'ok', 'result': 42})
                self.assertIn('42', self.invoke(root, 'check', root / 'client_count', expected=1))

            # Storing 128 excludes a promised i8 caller, even without any concrete demand.
            source.write_text(header + '128\n')
            self.assertIn('maximum.requires now needs', self.invoke(root, 'check', library, expected=1))
