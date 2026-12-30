"""Exercise the package review on checked Surface and Core implementations."""
import ctypes
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from core.tools.packages import migrate
from core.tools.packages.build import compiler_binary
from core.tools.packages.compiler import package_compiler
from core.tools.packages.comparison import compare, review, snapshot
from surface.tools.format_preview import preview

ROOT = Path(__file__).resolve().parents[3]
MIXED = ROOT / 'core/tests/integration/packages/mixed'


def _prices(root, provider, client):
    prices = root / 'prices'
    prices.mkdir()
    (prices / 'vive.toml').write_text('[package]\nlanguage="1"\nname="prices"\nversion="1"\n')
    (prices / 'lib.vive').write_text(provider)
    (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="shop"\nversion="1"\n'
                                    '[dependencies]\nprices="prices"\n')
    (root / 'lib.vive').write_text(client)


class PackageReview(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.old = shutil.copytree(MIXED, self.work / 'old')
        self.new = shutil.copytree(MIXED, self.work / 'new')

    def driver(self, action, cache, *args, root=None):
        return json.loads(subprocess.check_output([
            sys.executable, '-B', '-m', 'core.tools.packages.build', action, root or self.new,
            '--cache', self.work / cache, *args], cwd=ROOT))

    def test_move_and_signature(self):
        self.assertEqual(review(self.old, self.new)['changed_workers'], [])
        initial = self.driver('build', 'warm', '-o', self.work / 'original.so')
        graph = self.driver('calls', 'warm')['nodes']
        reader, = [name for name, row in graph.items() if row['sourceName'] == 'packet.read']
        policy = self.new / 'policy.vive'
        policy.rename(self.new / 'moved.vive')
        for file, old, new in [('vive.toml', 'policy.vive', 'moved.vive'),
                               ('interface.vive', 'index:word):bool', 'index extra:word):bool'),
                               ('moved.vive', 'valid(src, pos)', 'valid(src, pos, extra)'),
                               ('client.vive', 'index answer ?', 'index index answer ?')]:
            path = self.new / file
            path.write_text(path.read_text().replace(old, new))
        cmd = [sys.executable, '-B', '-m', 'surface.tools.package_review', self.old, self.new]
        run = subprocess.run([*cmd, '--check-contracts'], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(run.returncode, 1, run.stderr)
        report = json.loads(run.stdout)
        self.assertIn('packets@1/client.vive::packet.accept', report['affected_callers'])
        self.assertIn('packets@1/moved.vive::packet.valid', report['changed_workers'])
        self.assertEqual(report['changed_contracts']['packet.valid']['frame.logical']['after']['formals'][2],
                         ['extra', 'read'])
        cases = [(b'', 0, False), (bytes(4), 0, False), (b'\x01\0\0\0', 0, True),
                 (b'\0\x01\0\0\0', 1, True), (b'abcd', 1, False), (b'abcd', 2**64-1, False)]
        for data, offset, expected in cases:
            observed = self.driver('run', 'reference', '--entry', 'packet.accept', '--inputs',
                                   'hex:' + data.hex(), str(offset))
            self.assertEqual(observed, {'status': 'ok', 'result': expected})
        builds = {}
        for cache in ('warm', 'clean'):
            lib = self.work / (cache + '.so')
            result = self.driver('build', cache, '-o', lib)
            self.assertEqual(lib.stat().st_size, result['binary_bytes'])
            builds[cache] = result
            word = ctypes.c_uint64
            accept = ctypes.CDLL(str(lib)).vive_packet_accept
            accept.argtypes = [ctypes.c_void_p, ctypes.c_size_t, word, ctypes.POINTER(word)]
            accept.restype = ctypes.c_bool
            for data, offset, expected in cases:
                answer = word(99)
                self.assertTrue(accept(data, len(data), offset, ctypes.byref(answer)))
                self.assertEqual(answer.value, expected)

        # Reference must not prime this cache: the first post-edit build should
        # recheck the caller and moved declaration, but not the untouched reader.
        self.assertCountEqual(builds['warm']['reused'], [reader])
        self.assertCountEqual(builds['warm']['checked'] + [reader], builds['clean']['checked'])
        self.assertIn(reader, initial['checked'])

    def test_private_dispatch_swap_and_reorder(self):
        provider = ('pub fn price<T>(x:word):word => x\n'
                    'fn cheap(x:word):word => 2\n'
                    'fn steep(x:word):word => 3\n')
        client = ('import prices (price)\n'
                  'fn quote<T>(x:word):word => price<T>(x)\n'
                  'pub fn buy(x:word):word => quote<u8>(x)\n')
        first = 'bind price<u8> cheap\n'
        second = 'bind price<u16> steep\n'
        _prices(self.old, provider + first + second, client)
        # Keep the target list in order while changing which type selects each worker.
        _prices(self.new, provider + 'bind price<u16> cheap\nbind price<u8> steep\n', client)
        binary = compiler_binary()
        before = migrate.checked(self.old / 'prices', binary, self.work / 'before')
        after = migrate.checked(self.new / 'prices', binary, self.work / 'after')
        change = compare(before, after)
        self.assertEqual(change['changed_workers'], ['prices@1/lib.vive::price'])
        for field in ('changed_contracts', 'changed_effects', 'changed_direct_calls', 'changed_steps'):
            self.assertFalse(change[field], field)

        report = review(self.old, self.new)
        self.assertIn('shop@1/lib.vive::quote', report['affected_callers'])
        self.assertIn('shop@1/lib.vive::buy', report['affected_callers'])
        self.assertEqual(self.driver('run', 'shop', '--entry', 'buy', '--inputs', '7')['result'], 3)

        # Reordering whole registrations preserves both selections.
        (self.new / 'prices/lib.vive').write_text(provider + second + first)
        same = review(self.old, self.new)
        self.assertFalse(same['changed_workers'])
        self.assertFalse(same['affected_callers'])
        self.assertEqual(self.driver('run', 'shop', '--entry', 'buy', '--inputs', '7')['result'], 2)

    def test_receiver_registrations_on_imported_method_without_local_calls(self):
        method = 'pub method price<P,T>(out?:word) ok = out err =\n'
        for root, target in ((self.old, 'cheap'), (self.new, 'steep')):
            _prices(root, method, 'import prices (price)\n'
                    'pub record Coin\n'
                    'fn cheap<T>():word => 2\n'
                    'fn steep<T>():word => 3\n'
                    f'bind price<Coin,_> {target}\n')
        report = review(self.old, self.new)
        self.assertFalse(report['changed_contracts'])
        self.assertEqual(report['changed_workers'], ['prices@1/lib.vive::price'])

    def test_local_receiver_can_register_an_imported_target_in_an_archive(self):
        method = 'prices@1/lib.vive::price'
        for kind, parameters, params, binding in (('closed', 'P', '', 'Coin'), ('open', 'P,T', '<T>', 'Coin,_')):
            for root, target in ((self.old, 'cheap'), (self.new, 'steep')):
                case = root / kind
                case.mkdir()
                _prices(case, f'pub method price<{parameters}>(out?:word) ok = out err =\n'
                        f'pub fn cheap{params}():word => 2\npub fn steep{params}():word => 3\n',
                        'import prices (price)\npub import prices (cheap, steep)\npub record Coin\n'
                        f'bind price<{binding}> {target}\n')
                archive = case.with_suffix('.vpkg')
                self.driver('pack', 'cache', '--body', '*', '-o', archive, root=case)
                for project in (case, archive):
                    data = subprocess.check_output([
                        sys.executable, '-B', '-m', 'core.tools.packages.show', target, '--project', project,
                        '--callers', '--json'], cwd=ROOT)
                    caller, = json.loads(data)['callers']
                    self.assertTrue(caller['method_target'])
                    self.assertEqual(caller['procedure'], method)
            for name in (kind, kind + '.vpkg'):
                self.assertEqual(review(self.old / name, self.new / name)['changed_workers'], [method])

    def test_reexported_family_tracks_private_target(self):
        for root, target in ((self.old, 'cheap'), (self.new, 'steep')):
            _prices(root, 'pub interface Rate\n'
                    '  fn amount(self:&Self):word\n'
                    'pub record Offer<T> item:T\n'
                    'fn cheap<T>(x:&Offer<T>):word => 2\n'
                    'fn steep<T>(x:&Offer<T>):word => 3\n'
                    'impl<T> Rate for Offer<T>\n'
                    f'  amount = {target}\n', 'pub import prices (Rate, Offer)\n')
        report = review(self.old, self.new)
        self.assertFalse(report['changed_contracts'])
        # The reexport reaches only the selected implementation. The old
        # target leaves the graph and the replacement enters it.
        self.assertCountEqual(report['changed_workers'], [
            'prices@1/lib.vive::Rate_amount', 'prices@1/lib.vive::cheap', 'prices@1/lib.vive::steep'])

    def test_forwarding_override_changes_binding_without_changing_interface(self):
        for root in (self.old, self.new):
            (root / 'vive.toml').write_text('[package]\nlanguage=\"1\"\nname=\"prices\"\nversion=\"1\"\n')
            args = '..' if root == self.old else '.., fee: base'
            (root / 'lib.vive').write_text('fn charge(base fee:word):word => base + fee\n'
                                           f'pub fn price(base fee:word):word => charge({args})\n')
        report = review(self.old, self.new, explain_calls=True)
        self.assertFalse(report['changed_contracts'])
        change, = report['changed_direct_calls']
        before, = change['before']
        after, = change['after']
        self.assertEqual(before['callee'], 'prices@1/lib.vive::charge')
        self.assertEqual(after['callee'], before['callee'])
        self.assertEqual(before['places'][:2], ['base', 'fee'])
        self.assertEqual(after['places'][:2], ['base', 'base'])
        self.assertNotEqual(after['success'], after['refusal'])

    def test_added_default_exposes_positional_rebinding(self):
        for root, extra in ((self.old, ''), (self.new, ', fee:word=7')):
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="prices"\nversion="1"\n')
            (root / 'lib.vive').write_text(f'fn total(base:word, units:word=2{extra}):word => base * units\n'
                                           'pub fn price(base:word):word => total(.., 5)\n')
        change, = review(self.old, self.new, explain_calls=True)['changed_direct_calls']

        def overridden(side):
            call, = change[side]
            return [a['formal'] for a in call['arguments'] if a.get('literal') == '5']

        self.assertEqual(overridden('before'), ['units'])
        self.assertEqual(overridden('after'), ['fee'])
    def test_intermediate_width_is_visible_across_an_unchanged_public_frame(self):
        for root, width in ((self.old, 'u8'), (self.new, 'u16')):
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="width"\nversion="1"\n')
            (root / 'lib.vive').write_text(
                f'fn bump(n:{width}):{width} => n +% 1\n'
                f'pub fn main(n:u8):word => word(bump({width}(n)))\n')
        report = json.loads(subprocess.check_output([
            sys.executable, '-B', '-m', 'surface.tools.package_review', self.old, self.new,
            '--explain-steps', '--explain-calls'], cwd=ROOT))
        self.assertFalse(any(key.startswith('frame') for key in report['changed_contracts'].get('main', {})))
        change, = [row for row in report['changed_steps'] if 'width@1/lib.vive::bump' in row['callers']]
        first = next(row for row in change['code'] if row['pc'] == 0)
        for side, width, maximum in [('before', 'u8', 255), ('after', 'u16', 65535)]:
            op = first[side]['step']['op']['scalar']['instr']['integer']['op']
            self.assertEqual(op['fn'], 'wrapAdd')
            self.assertEqual(op['src'], {'width': width, 'signed': False})
            self.assertEqual(op['dst']['hi'], maximum)
        self.assertNotIn('changed_steps', review(self.old, self.new))
        self.assertEqual(review(self.new, self.new, explain_steps=True)['changed_steps'], [])

    def test_changed_borrow_origin_and_slot_removal(self):
        for root, origin in ((self.old, 'left'), (self.new, 'right')):
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="view"\nversion="1"\n')
            (root / 'lib.vive').write_text('pub record Row n:word\n'
                                           f'pub fn lend(left right:&Row) -> item:&word@{origin} => &{origin}.n\n')
        change, = review(self.old, self.new, explain_steps=True)['changed_steps']
        loan = next(row for row in change['slots'] if row['slot'] == 2)
        self.assertEqual((loan['before']['loanFrom'], loan['after']['loanFrom']), ('left', 'right'))
        (self.new / 'lib.vive').write_text('pub fn main():word => 1\n')
        changes = review(self.old, self.new, explain_steps=True)['changed_steps']
        removed = next(row for row in changes if 'view@1/lib.vive::lend' in row['callers'])
        self.assertTrue(all('after' not in row for row in removed['code']))
        self.assertIn('item', removed['success']['before'])
        self.assertIsNone(removed['success']['after'])

    def test_checked_spacing_preserves_literals_comments_and_adjacent_syntax(self):
        source = self.work / 'input.vive'
        original = b'''fn first<T>( x:T ,y:T ):T => x
pub fn main():word
  data:=b"a,b" # keep( a,b )
  return first<word>( data.len,0 )
'''
        expected = b'''fn first<T>(x:T, y:T):T => x
pub fn main():word
  data := b"a,b" # keep( a,b )
  return first<word>(data.len, 0)
'''
        source.write_bytes(original)
        self.assertEqual(preview(source), expected)
        self.assertEqual(source.read_bytes(), original)
        source.write_bytes(expected)
        self.assertEqual(preview(source), expected)
        source.write_bytes(original.replace(b'data.len', b'missing'))
        with self.assertRaisesRegex(ValueError, 'missing'):
            preview(source)
        source.write_bytes(b'import another\n' + original)
        with self.assertRaisesRegex(ValueError, 'standalone'):
            preview(source)

    def test_provider_and_stale_inputs(self):
        manifest = self.new / 'vive.toml'
        manifest.write_text(manifest.read_text() + '\n[providers]\n"policy.vive"="policy-core.vive"\n')
        report = review(self.old, self.new)
        self.assertEqual(report['changed_providers']['packets@1']['after'], {'policy.vive': 'policy-core.vive'})
        self.assertIn('packets@1/client.vive::packet.accept', report['affected_callers'])
        binary = compiler_binary()
        with package_compiler(binary) as compiler:
            state = snapshot(self.new, (), binary, compiler, self.work)
        (self.new / 'policy-core.vive').write_text('')
        with self.assertRaisesRegex(ValueError, 'stale'):
            state.verify()

    def test_dependency_write_reaches_unchanged_caller(self):
        for root in (self.old, self.new):
            leaf = root / 'leaf'
            leaf.mkdir()
            (leaf / 'vive.toml').write_text('[package]\nlanguage="1"\nname="leaf"\nversion="1"\n')
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\n'
                                             '[dependencies]\nleaf="leaf"\n')
            (root / 'lib.vive').write_text('import leaf (touch)\n'
                                           'pub proc forward in dst:mutbytes src:bytes i:word ok = err =\n'
                                           '  call touch dst src i ?\n  return ok\nend\n')
            op = 'bytes.load tmp dst i' if root == self.old else 'bytes.store dst i tmp'
            (leaf / 'lib.vive').write_text('pub proc touch in dst:mutbytes src:bytes i:word ok = err =\n'
                                           '  locals tmp:word\n  bytes.load tmp src i ?\n'
                                           f'  {op} ?\n  return ok\nend\n')
        report = review(self.old, self.new)
        self.assertIn('app@1/lib.vive::forward', report['affected_callers'])
        self.assertEqual(report['changed_effects']['forward']['during']['writes'], {'before': 0, 'after': 1})

    def test_refusal_and_lost_loan(self):
        for root in (self.old, self.new):
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="loan"\nversion="1"\n')
            (root / 'lib.vive').write_text('pub record Row n:word\n'
                                           'pub fn lend(x:&Row) -> item:&word@x => &x.n\n'
                                           'pub fn inc(x:word):word => x\n')
        src = self.new / 'lib.vive'
        initial = src.read_text()
        src.write_text(initial.replace(':word => x\n', ':word => x + 1\n'))
        report = review(self.old, self.new)
        guarantees = report['changed_contracts']['inc']['ensures']
        self.assertIn('withoutRefusal', guarantees['before'])
        self.assertNotIn('withoutRefusal', guarantees['after'])
        self.assertIsNone(report['changed_effects']['inc']['refusal']['before'])
        self.assertFalse(report['changed_effects']['inc']['refusal']['after']['writes'])
        src.write_text(initial.replace('inc(x:word):word => x',
                                       'inc(x:word) -> out:word ! why:word\n'
                                       '  on fail return 7\n  return x + 1'))
        changes = review(self.old, self.new)['changed_contracts']
        refusal = changes['inc']['frame.refusal']
        self.assertEqual(refusal, {'before': ['x'], 'after': ['x', 'why']})
        src.write_text(src.read_text().replace('@x', '@missing'))
        result = subprocess.run([sys.executable, '-B', '-m', 'surface.tools.package_review', self.old, self.new],
                                cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn('missing', json.loads(result.stderr)['message'])
        self.assertEqual(result.stdout, '')

    def test_packed_reexport_keeps_the_checked_body_in_either_order(self):
        def package(path, name, source, dependencies=''):
            path.mkdir()
            (path / 'vive.toml').write_text(f'[package]\nlanguage="1"\nname="{name}"\nversion="1"\n'
                                            f'[dependencies]\n{dependencies}')
            (path / 'lib.vive').write_text(source)

        for root, fee in ((self.old, 7), (self.new, 8)):
            firm = root / 'firm'
            package(firm, 'firm', 'pub import "detail.vive" (fee as Price)\n')
            (firm / 'detail.vive').write_text(f'pub fn fee(x:word):word => x +% {fee}\n')
            self.driver('pack', 'cache', '--body', 'Price', '-o', root / 'firm.vpkg', root=firm)
            relay = root / 'relay'
            package(relay, 'relay', 'pub import firm (Price as Amount)\n', 'firm={artifact="../firm.vpkg"}\n')
            self.driver('pack', 'cache', '-o', root / 'relay.vpkg', root=relay)

            # Dependencies load by alias. Only the direct archive carries fee's body.
            for alias in ('firm', 'zed'):
                package(root / f'reader-{alias}', 'reader', 'pub import relay (Amount)\n',
                        'relay={artifact="../relay.vpkg"}\n'
                        f'{alias}={{package="firm", artifact="../firm.vpkg"}}\n')

        same = review(self.old / 'reader-firm', self.old / 'reader-zed', explain_calls=True, explain_steps=True)
        unchanged = ('changed_contracts', 'changed_effects', 'changed_providers', 'changed_direct_calls',
                     'affected_callers')
        for field in (*unchanged, 'changed_workers', 'changed_steps'):
            self.assertFalse(same[field], field)

        for alias in ('firm', 'zed'):
            with self.subTest(alias=alias):
                reader = f'reader-{alias}'
                report = review(self.old / reader, self.new / reader, explain_calls=True, explain_steps=True)
                for field in unchanged:
                    self.assertFalse(report[field], field)
                self.assertEqual(report['changed_workers'], ['firm@1/detail.vive::fee'])
                change, = report['changed_steps']
                self.assertEqual(change['callers'], report['changed_workers'])
                self.assertTrue(change['code'])

    def test_packing_does_not_add_unexported_supplier_roots(self):
        for root, delta in ((self.old, 1), (self.new, 2)):
            _prices(root, 'pub fn price(x:word):word => x\n'
                    f'pub fn hidden(x:word):word => price(x) +% {delta}\n',
                    'pub import prices (price)\n')
            self.driver('pack', 'cache', '--body', '*', '-o', root / 'shop.vpkg', root=root)
        for old, new in ((self.old, self.new), (self.old / 'shop.vpkg', self.new / 'shop.vpkg')):
            report = review(old, new, explain_steps=True)
            self.assertEqual(report['changed_workers'], [])
            self.assertEqual(report['changed_steps'], [])

    def test_reexported_storage_tracks_only_the_selected_disposer(self):
        for root, fee in ((self.old, 1), (self.new, 2)):
            _prices(root, f'''opaque record Grain dispose via close item:word
opaque record Spare dispose via discard item:word
record Batch<E,F> item:E
extern c fn note(x:word) = grain_release
fn close(x:word)
  note(x +% {fee})
fn discard(x:word)
  note(x +% {fee})
fn reserve<S,T>():word
  let cells:slots<S>
  slots.init cells 1 ?
  drop cells
  let other:slots<T>
  slots.init other 1 ?
  drop other
  return 19
fn relay<X,Y>():word => reserve<Y,X>()
pub fn forward<T>():word => relay<T,Batch<Grain,Spare>>()
pub fn plain<T>():word => relay<T,u8>()
pub fn hidden<T>():word => relay<T,Spare>()
''', 'pub import prices (forward, plain)\n')
            with (root / 'prices/vive.toml').open('a') as manifest:
                manifest.write('[native]\ntrust=["prices@1/lib.vive"]\n')
            self.driver('pack', 'cache', '--body', '*', '-o', root / 'shop.vpkg', root=root)

        # This is a checked dependency, not a claim that an empty store calls close.
        # Spare is phantom in Batch, and hidden is not a review root.
        for old, new in ((self.old, self.new), (self.old / 'shop.vpkg', self.new / 'shop.vpkg')):
            with self.subTest(project=old):
                report = review(old, new, explain_calls=True, explain_steps=True)
                self.assertFalse(report['changed_contracts'])
                self.assertEqual(report['changed_workers'], ['prices@1/lib.vive::close'])
                self.assertCountEqual(report['affected_callers'], [
                    'prices@1/lib.vive::reserve', 'prices@1/lib.vive::relay', 'prices@1/lib.vive::forward'])
                change, = report['changed_steps']
                self.assertEqual(change['callers'], report['changed_workers'])
                self.assertTrue(change['code'])

    def test_receiver_forwards_stored_type_and_cleanup_callers(self):
        for root, fee in ((self.old, 1), (self.new, 2)):
            _prices(root, f'''record Choice derive copy forget
opaque record Grain dispose via close item:word
extern c fn note(x:word) = grain_release
fn charge(x:word)
  note(x +% {fee})
pub fn close(x:word)
  charge(x)
method choose<P,S,T>(out?:word) ok = out err =
fn reserve<A,B>():word
  let cells:slots<A>
  slots.init cells 1 ?
  drop cells
  return 19
bind choose<Choice,_,_> reserve
fn relay<P,S,T>():word => choose<P,S,T>()
pub fn forward<T>():word => relay<Choice,Grain,T>()
''', 'pub import prices (forward, close)\n')
            with (root / 'prices/vive.toml').open('a') as manifest:
                manifest.write('[native]\ntrust=["prices@1/lib.vive"]\n')
        report = review(self.old, self.new)
        self.assertEqual(report['changed_workers'], ['prices@1/lib.vive::charge'])
        self.assertIn('prices@1/lib.vive::close', report['affected_callers'])
        self.assertIn('prices@1/lib.vive::forward', report['affected_callers'])
        data = subprocess.check_output([
            sys.executable, '-B', '-m', 'core.tools.packages.show', 'close', '--project', self.new,
            '--callers', '--json'], cwd=ROOT)
        callers = json.loads(data)['callers']
        self.assertCountEqual([c['procedure'] for c in callers],
                              ['prices@1/lib.vive::forward', 'prices@1/lib.vive::reserve'])
        for caller in callers:
            self.assertEqual(caller['calls'], [])

    def check_open_storage(self, routes, exports, callers, *, worker='close', public_grain=False,
                           reserve_result='19'):
        visibility = 'pub ' if public_grain else ''
        for root, fee in ((self.old, 1), (self.new, 2)):
            _prices(root, f'''{visibility}opaque record Grain dispose via close item:word
opaque record Spare dispose via discard item:word
extern c fn note(x:word) = grain_release
fn close(x:word)
  note(x +% {fee})
fn discard(x:word)
  note(x +% {fee})
fn reserve<A,B>():word
  let cells:slots<A>
  slots.init cells 1 ?
  drop cells
  return {reserve_result}
''' + routes, f'pub import prices ({exports})\n')
            with (root / 'prices/vive.toml').open('a') as manifest:
                manifest.write('[native]\ntrust=["prices@1/lib.vive"]\n')
            self.driver('pack', 'cache', '--body', '*', '-o', root / 'shop.vpkg', root=root)

        prefix = 'prices@1/lib.vive::'
        supplier = review(self.old / 'prices', self.new / 'prices')
        self.assertCountEqual(supplier['changed_workers'], [prefix + 'close', prefix + 'discard'])
        for old, new in ((self.old, self.new), (self.old / 'shop.vpkg', self.new / 'shop.vpkg')):
            with self.subTest(project=old):
                report = review(old, new, explain_steps=True)
                self.assertFalse(report['changed_contracts'])
                self.assertEqual(report['changed_workers'], [prefix + worker])
                self.assertCountEqual(report['affected_callers'], [prefix + name for name in callers])
                change, = report['changed_steps']
                self.assertEqual(change['callers'], report['changed_workers'])
                self.assertTrue(change['code'])

    def test_open_receiver_refines_storage_in_its_caller(self):
        # Only Grain can reach bypass. The storage belongs to reserve,
        # not to choose or its target.
        self.check_open_storage('''method choose<P,S,T>(out?:word) ok = out err =
fn bypass<A,B>():word => 19
bind choose<Grain,_,_> bypass
pub fn forward<P>():word => reserve<P,word>()
''', 'Grain, forward', ['reserve', 'forward'], public_grain=True, reserve_result='choose<A,Grain,word>()')

    def test_open_storage_survives_methods_supplied_by_the_client(self):
        # permit has no target yet. The only installed finish target
        # bypasses Grain storage, but a client may register another.
        # It cannot register finish for the supplier's Choice in blocked.
        self.check_open_storage('''pub record Choice derive copy forget
pub record Other derive copy forget
pub method permit<Q>(out?:word) ok = out err =
pub method finish<Q>(out?:word) ok = out err =
fn bypass():word => 19
bind finish<Other> bypass
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Choice,_,_> reserve
bind choose<Choice,Grain,Other> bypass
pub fn forward<Q>():word => reserve<Grain,Q>() +% reserve<Q,word>() +% permit<Q>()
pub fn selected<P,Q>():word => choose<P,Grain,Q>() +% permit<Q>()
pub fn alternate<P,Q>():word => finish<Q>() +% choose<P,Grain,Q>()
pub fn blocked<P>():word => finish<P>() +% choose<P,Spare,word>()
''', 'Choice, Other, permit, finish, forward, selected, alternate, blocked',
                                ['reserve', 'choose', 'forward', 'selected', 'alternate'])

        client = self.work / 'client'
        client.mkdir()
        (client / 'lib.vive').write_text('''import shop (Choice, permit, finish, forward, selected, alternate)
record Buyer derive copy forget
fn consent():word => 1
bind permit<Buyer> consent
bind finish<Buyer> consent
pub fn buy():word => forward<Buyer>() +% selected<Choice,Buyer>() +% alternate<Choice,Buyer>()
''')
        for dependency in ('"../new"', '{artifact="../new/shop.vpkg"}'):
            with self.subTest(dependency=dependency):
                (client / 'vive.toml').write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n'
                                                  f'[dependencies]\nshop={dependency}\n')
                graph = self.driver('calls', 'cache', '--entry', 'buy', root=client)['nodes']
                for method in ('permit', 'finish'):
                    row, = [node for node in graph.values() if node['sourceName'] == method]
                    self.assertIn('consent', [graph[target]['sourceName'] for target in row['targets']])

    def test_client_policy_override_can_replace_a_constrained_default(self):
        # Choice is the only receiver of choose. Its exact overrides
        # skip storage when the default forces Q to Choice. Only a policy,
        # not an ordinary generic, can acquire a new binding in the client.
        self.check_open_storage('''pub record Choice derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Choice,_,_> reserve
fn bypass():word => 7
bind choose<Choice,Grain,Choice> bypass
bind choose<Choice,Spare,Choice> bypass
bind choose<Choice,Spare,word> bypass
pub policy fn permit<Q>():word => choose<Q,Spare,word>()
pub policy fn approve<Q>():word => choose<Q,Spare,word>()
pub fn ordinary<Q>():word => choose<Q,Spare,word>()
bind approve<Choice> bypass
bind ordinary<Choice> bypass
pub fn first<P,Q>():word => choose<P,Grain,Q>() +% permit<Q>()
pub fn second<P,Q>():word => approve<Q>() +% choose<P,Grain,Q>()
pub fn blocked<P,Q>():word => ordinary<Q>() +% choose<P,Spare,Q>()
''', 'Choice, permit, approve, ordinary, first, second, blocked', ['reserve', 'choose', 'first', 'second'])

        self.check_storage_client('''import shop (Choice, permit, approve, first, second)
record Buyer derive copy forget
fn consent():word => 1
bind permit<Buyer> consent
bind approve<Buyer> consent
pub fn buy():word => first<Choice,Buyer>() +% second<Choice,Buyer>()
''', 40)

    def test_slice_policy_keeps_authored_registration_rights(self):
        # All three slice workers are physically private. Only the first
        # two accept a client binding, even through the renamed facade.
        self.check_open_storage('''pub record Choice derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Choice,_,_> reserve
fn bypass():word => 7
bind choose<Choice,Grain,Choice> bypass
bind choose<Choice,Spare,Choice> bypass
bind choose<Choice,Spare,word> bypass
pub method permit<Q>(child:mutslice<word> out?:word) ok = out err =
pub policy fn approve<Q>(edit child:mutslice<word>):word => choose<Q,Spare,word>()
method local_fee<Q>(child:mutslice<word> out?:word) ok = out err =
fn existing(edit child:mutslice<word>):word => 1
bind permit<Choice> existing
bind local_fee<Choice> existing
pub fn first<P,Q>(edit child:mutslice<word>):word => choose<P,Grain,Q>() +% permit<Q>(edit child)
pub fn second<P,Q>(edit child:mutslice<word>):word => approve<Q>(edit child) +% choose<P,Grain,Q>()
pub fn blocked<P,Q>(edit child:mutslice<word>):word => local_fee<Q>(edit child) +% choose<P,Spare,Q>()
''', 'Choice, permit as bid, approve, first, second, blocked', ['reserve', 'choose', 'first', 'second'])
        self.check_storage_client('''import shop (Choice, bid, approve, first, second)
record Buyer derive copy forget
fn consent(edit child:mutslice<word>):word => 1
bind bid<Buyer> consent
bind approve<Buyer> consent
pub fn buy():word
  using data:buffer<word> := ..0
  a := first<Choice,Buyer>(edit data[..])
  return a +% second<Choice,Buyer>(edit data[..])
''', 40)

    def check_storage_client(self, source, expected):
        client = self.work / 'client'
        client.mkdir()
        (client / 'lib.vive').write_text(source)
        for dependency in ('"../new"', '{artifact="../new/shop.vpkg"}'):
            with self.subTest(dependency=dependency):
                (client / 'vive.toml').write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n'
                                                  f'[dependencies]\nshop={dependency}\n')
                self.assertEqual(self.driver('run', 'cache', '--entry', 'buy', '--inputs', root=client),
                                 {'status': 'ok', 'result': expected})

    def test_client_interface_members_agree_on_associated_storage(self):
        # Both repetitions and sibling members imply T = Grain. The
        # unrelated Offer can still associate word with that same buyer.
        # The private relay delays the second Store use until dispatch.
        self.check_open_storage('''pub interface Store<Item>
  fn prepare(self:&Self):word
  fn price(self:&Self):word
pub interface Offer<Item>
  fn quote(self:&Self):word
record Choice derive copy forget
fn bypass(p:&Choice):word => 0
fn relay<P>(p:&P):word => Store.price<P,Grain>(p)
bind relay<Choice> bypass
pub fn repeated<P,T>(p:&P):word
  _ := Store.prepare<P,T>(p)
  _ := Store.prepare<P,Grain>(p)
  return reserve<T,word>()
pub fn siblings<P,T>(p:&P):word
  _ := Store.prepare<P,T>(p)
  _ := Offer.quote<P,word>(p)
  _ := relay<P>(p)
  return reserve<T,word>()
pub fn blocked<P>(p:&P):word
  _ := Store.prepare<P,u8>(p)
  _ := Store.price<P,word>(p)
  return reserve<Spare,word>()
''', 'Grain, Store, Offer, repeated, siblings, blocked', ['reserve', 'repeated', 'siblings'], public_grain=True)
        self.check_storage_client('''import shop (Grain, Store, Offer, repeated, siblings)
record Buyer amount:word derive copy forget
fn cost(self:&Buyer):word => self.amount
impl Store<Grain> for Buyer
  prepare = cost
  price = cost
impl Offer<word> for Buyer
  quote = cost
pub fn buy():word
  buyer := Buyer(3)
  return repeated<Buyer,Grain>(&buyer) +% siblings<Buyer,Grain>(&buyer)
''', 38)

    def test_open_receiver_excludes_an_overridden_caller_tuple(self):
        # Only Choice can select reserve. It skips relay's body but
        # reaches the same method through the other generic body.
        self.check_open_storage('''pub record Choice derive copy forget
pub record Other derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
fn bypass():word => 19
bind choose<Choice,_,_> reserve
bind choose<Other,Grain,word> bypass
fn relay<P>():word => choose<P,Grain,word>()
bind relay<Choice> bypass
fn alternate<P>():word => choose<P,Spare,word>()
bind alternate<Other> bypass
pub fn forward<P>():word => relay<P>()
pub fn selected<P>():word => alternate<P>()
''', 'Choice, Other, forward, selected', ['reserve', 'choose', 'alternate', 'selected'], worker='discard')

    def test_open_receiver_keeps_the_callers_integer_bound(self):
        # The two Spare applications have the same argument shapes.
        # Only the unbounded caller can supply the nominal Choice.
        self.check_open_storage('''pub record Choice derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
fn bypass():word => 19
bind choose<Choice,_,_> reserve
bind choose<word,Grain,word> bypass
bind choose<word,Spare,word> bypass
pub fn forward<P:integer>():word => choose<P,Grain,word>()
pub fn bounded<P:integer>():word => choose<P,Spare,word>()
pub fn selected<P>():word => choose<P,Spare,word>()
''', 'Choice, forward, bounded, selected', ['reserve', 'choose', 'selected'], worker='discard')

    def test_only_selected_bodies_require_inferred_keys(self):
        # Ticket can select reserve but cannot satisfy ref.hash. Both
        # policies can skip the hash for a client record, even if the
        # supplier had no registrations when it published relay.
        self.check_open_storage('''pub resource Ticket id:word
pub record Rate amount:word derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Ticket,_,_> reserve
fn bypass():word => 1
bind choose<word,Grain,word> bypass
bind choose<word,Spare,word> bypass
fn key<P>(p:&P):word
  let h:word
  ref.hash(h, p)
  return h
pub policy fn fee<R,P>(p:&P):word => key<P>(p)
pub policy fn price<R,P>(p:&P):word => key<P>(p)
fn cap(p:&word):word => 1
bind price<Rate,word> cap
fn relay<R,P>(p:&P):word => fee<R,P>(p)
pub fn first<R,P>(p:&P):word => relay<R,P>(p) +% choose<P,Grain,word>()
pub fn second<R,P>(p:&P):word => choose<P,Grain,word>() +% price<R,P>(p)
pub fn blocked<P>(p:&P):word
  let h:word
  ref.hash(h, p)
  return h +% choose<P,Spare,word>()
pub fn indirect<P>(p:&P):word => choose<P,Spare,word>() +% key<P>(p)
pub fn both<R,P>(p:&P):word
  let h:word
  ref.hash(h, p)
  return h +% relay<R,P>(p) +% choose<P,Spare,word>()
''', 'Ticket, fee, price, first, second, blocked, indirect, both', ['reserve', 'choose', 'first', 'second'])

        client = self.work / 'client'
        client.mkdir()
        for dependency in ('"../new"', '{artifact="../new/shop.vpkg"}'):
            (client / 'vive.toml').write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n'
                                              f'[dependencies]\nshop={dependency}\n')
            for override in (False, True):
                bindings = 'bind fee<Buyer,Ticket> cost\nbind price<Buyer,Ticket> cost\n' if override else ''
                (client / 'lib.vive').write_text('''import shop (Ticket, fee, price, first, second)
record Buyer derive copy forget
fn cost(p:&Ticket):word => 1
''' + bindings + '''pub fn buy(p:&Ticket):word => first<Buyer,Ticket>(p) +% second<Buyer,Ticket>(p)
''')
                with self.subTest(dependency=dependency, override=override):
                    if override:
                        self.driver('check', 'cache', root=client)
                    else:
                        with self.assertRaises(subprocess.CalledProcessError) as err:
                            subprocess.check_output([ROOT / 'vive', 'package', 'check', client, '--cache',
                                                     self.work / 'cache'], stderr=subprocess.STDOUT)
                        self.assertIn(b'does not satisfy the key bound', err.exception.output)

    def test_only_selected_faults_require_disposal_of_live_residents(self):
        # Ticket is held across both calls. Only a client-defined safe
        # override of the first call can reach reserve with that resident.
        policy = '''pub policy proc {name}<Q>(value?:word) ok = value err =
  fault
end
'''
        held = '''pub proc {name}<P,Q>(item:P,value?:word) ok = value err =
  call {target} value ?
  drop value
  call choose<P,{stored},word> value ?
  return ok
end
'''
        self.check_open_storage('''pub resource Ticket id:word
record Price derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Ticket,_,_> reserve
''' + policy.format(name='permit') + policy.format(name='approve') + '''fn cap():word => 1
bind approve<Price> cap
proc relay<Q>(value?:word) ok = value err =
  call permit<Q> value ?
  return ok
end
''' + held.format(name='direct', target='permit<Q>', stored='Grain')
    + held.format(name='via', target='relay<Q>', stored='Grain')
    + held.format(name='installed', target='approve<Q>', stored='Grain')
    + held.format(name='blocked', target='relay<word>', stored='Spare'),
                                'Ticket, permit, approve, direct, via, installed, blocked',
                                ['reserve', 'choose', 'direct', 'via', 'installed'])

        client = self.work / 'client'
        client.mkdir()
        for dependency in ('"../new"', '{artifact="../new/shop.vpkg"}'):
            (client / 'vive.toml').write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n'
                                              f'[dependencies]\nshop={dependency}\n')
            for call in ('direct', 'via', 'installed', 'blocked'):
                for override in (False, True):
                    bindings = 'bind permit<Buyer> safe\nbind approve<Buyer> safe\n' if override else ''
                    (client / 'lib.vive').write_text(f'''import shop (Ticket, permit, approve, {call})
record Buyer derive copy forget
fn safe():word => 1
{bindings}pub proc buy(item:Ticket,value?:word) ok = value err =
  call {call}<Ticket,Buyer> item value ?
  return ok
end
''')
                    with self.subTest(dependency=dependency, call=call, override=override):
                        outcome = subprocess.run([ROOT / 'vive', 'package', 'check', client, '--cache',
                                                  self.work / 'cache'], text=True, capture_output=True)
                        if override and call != 'blocked':
                            self.assertEqual(outcome.returncode, 0, outcome.stderr)
                        else:
                            self.assertEqual(outcome.returncode, 1, outcome.stderr)
                            self.assertIn('has no implicit disposer', outcome.stderr)

    def test_selected_byte_window_must_have_no_padding_or_restricted_bits(self):
        self.check_open_storage('''pub record Pair<T> repr C small:u8 big:T
method small<P>(out?:word) ok = out err =
method large<P>(out?:word) ok = out err =
method refined<P>(out?:word) ok = out err =
fn safe():word => 9
bind small<u8> safe
bind large<word> safe
bind refined<range<0,9>> safe
fn project<T>(data:view<T>):word
  let raw:bytes
  view.open raw data 0 1 ?
  drop raw
  return 1
pub fn packed<P>(data:view<Pair<P>>):word => project(data) +% small<P>() +% reserve<Grain,P>()
pub fn padded<P>(data:view<Pair<P>>):word => project(data) +% large<P>() +% reserve<Spare,P>()
pub fn partial<P>(data:view<P>):word => project(data) +% refined<P>() +% reserve<Spare,P>()
''', 'Pair, packed, padded, partial', ['reserve', 'packed'])

    def test_byte_projection_checks_specialized_slots(self):
        root = self.work / 'views'
        root.mkdir()
        (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="views"\nversion="1"\n')
        source = '''pub record Pair<T> repr C small:u8 big:T
fn project<T>(data:view<T>):word
  let raw:bytes
  view.{op} raw data 0 1 ?
  drop raw
  return 1
pub fn probe(data:view<{element}>):word => project(data)
'''
        # Selecting a different generic can introduce aliases for project.
        binding = '''fn choose<T>():word => 0
fn exact():word => 1
bind choose<u8> exact
pub fn other():word => choose<u8>()
'''
        path = root / 'lib.vive'
        for extra in ('', binding):
            for op, element, error in (
                ('open', 'Pair<u8>', None),
                ('open', 'Pair<word>', 'no padding'),
                ('int_bytes', 'u8', None),
                ('int_bytes', 'Pair<u8>', 'not an integer type'),
                ('int_bytes', 'range<0,9>', 'unrestricted fields'),
            ):
                with self.subTest(op=op, element=element, binding=bool(extra)):
                    path.write_text(source.format(op=op, element=element) + extra)
                    outcome = subprocess.run([ROOT / 'vive', 'package', 'check', root, '--cache',
                                              self.work / 'cache'], text=True, capture_output=True)
                    self.assertEqual(outcome.returncode, 1 if error else 0, outcome.stderr)
                    if error:
                        self.assertIn(error, outcome.stderr)

    def test_isolation_depends_on_the_selected_worker(self):
        self.check_open_storage('''method small<P>(out?:word) ok = out err =
method large<P>(out?:word) ok = out err =
fn safe():word => 9
bind small<i8> safe
bind large<word> safe
method either<P>(out?:word) ok = out err =
bind either<i8> safe
bind either<word> safe
fn unsafe_leaf():word
  note(1)
  return 2
fn pair<P,Q>():word => 2
bind pair<word,word> unsafe_leaf
fn step<P>():word => pair<P,word>()
fn alone<P>():word
  isolated invoke step<P>(x)?
  return x
pub fn allowed<P>():word => alone<P>() +% small<P>() +% reserve<Grain,P>()
pub fn blocked<P>():word => alone<P>() +% large<P>() +% reserve<Spare,P>()
fn inside<P>():word => small<P>()
pub fn mixed<P>():word
  isolated invoke inside<P>(x)?
  return x +% either<P>() +% reserve<Grain,P>()
''', 'allowed, blocked, mixed', ['reserve', 'allowed', 'mixed'])

    def test_native_dispatch_key_is_not_worker_storage(self):
        # The same nominal reaches exact and generic workers. Only
        # storing it in the worker's transitive frame blocks permission.
        self.check_open_storage('''method select<P>(out?:word) ok = out err =
fn safe():word => 9
bind select<Grain> safe
fn send<P>():word => 5
bind send<Grain> safe
fn relay<P>():word => send<P>()
fn store<P>():word
  using cells := slots.init<P>(1)
  return 2
fn inner<P>():word => store<P>()
pub fn exact<P>():word
  isolated invoke send<P>(x)?
  return x +% select<P>() +% reserve<P,word>()
pub fn forwarded<P>():word
  isolated invoke relay<P>(x)?
  return x +% select<P>() +% reserve<P,word>()
pub fn permitted<P>():word
  permit[] invoke relay<P>(x)?
  return x +% select<P>() +% reserve<P,word>()
pub fn blocked<P>():word
  isolated invoke inner<P>(x)?
  return x +% select<P>() +% reserve<Spare,word>()
pub fn unsafe<P>():word
  permit[] invoke inner<P>(x)?
  return x +% select<P>() +% reserve<Spare,word>()
''', 'Grain, exact, forwarded, permitted, blocked, unsafe',
                                ['reserve', 'exact', 'forwarded', 'permitted'], public_grain=True)

    def test_native_storage_in_an_overridable_default_is_not_an_isolation_promise(self):
        source = """opaque record Grain dispose via close item:word
fn close(x:word)
  return
fn reserve<S,T>():word
  using cells := slots.init<S>(1)
  return 19
fn bypass():word => 9
bind reserve<Grain,word> bypass
pub fn forward<T>():word => reserve<Grain,T>()
pub fn relay<U>():word => forward<U>()
fn route<P,Q>():word => relay<P>()
pub fn fixed<U>():word => route<word,U>()
pub fn pure():word => relay<word>()
pub fn stored():word => relay<u8>()
"""
        root = self.work / 'facade'
        root.mkdir()
        _prices(root, source, 'pub import prices (forward, relay, fixed, pure, stored)\n')
        supplier = root / 'prices'
        archive = self.work / 'prices.vpkg'
        self.driver('pack', 'publish', '-o', archive, root=supplier)
        for pkg in (supplier, archive, root):
            with self.subTest(pkg=pkg.name):
                rows = self.driver('contract', 'publish', root=pkg)
                for worker in ('forward', 'relay', 'stored'):
                    self.assertFalse({'workerSafe', 'isolated'}.intersection(rows[worker]['ensures']))
                    self.assertNotIn('effects', rows[worker])
                for worker in ('fixed', 'pure'):
                    self.assertTrue({'workerSafe', 'isolated'}.issubset(rows[worker]['ensures']))
                    self.assertEqual(rows[worker]['effects'], [])

    def test_missing_dormant_binding_excludes_only_its_own_guard(self):
        # Isolation still checks the written call. No executable edge
        # selected narrow, so it must be settled in the permission batch.
        self.check_open_storage('''method select<P>(out?:word) ok = out err =
fn safe():word => 9
bind select<i8> safe
bind select<word> safe
method narrow<P>(out?:word) ok = out err =
bind narrow<i8> safe
pub proc show<P>(out?:word) ok = out err =
  call select<P> out ?
  drop out
  call reserve<Grain,P> out ?
  return ok
unused:
  call.isolated narrow<P> out ?
  return ok
end
''', 'show', ['reserve', 'show'])

    def test_concrete_permission_closure_shares_the_open_search_budget(self):
        # The symbolic frontier has just one choice. The two concrete
        # recursive calls generate every permutation of its arguments.
        def routes(types):
            params = 'ABCDEFGHIJKL'[:len(types)]
            names = ','.join(params)
            rotate = ','.join(params[1:] + params[0])
            swap = ','.join(params[1::-1] + params[2:])
            return f'''method select<{names}>(out?:word) ok = out err =
fn safe():word => 9
bind select<{','.join(types)}> safe
fn step<{names}>(n:word):word
  if n == 0
    return 0
  if n == 1
    return step<{rotate}>(0)
  return step<{swap}>(n -% 1)
pub fn show<{names}>(n:word):word
  isolated invoke step<{names}>(n, x)?
  return x +% select<{names}>() +% reserve<Grain,A>()
'''

        types = ['word', 'i8', 'u8', 'i16', 'u16', 'i32', 'u32', 'i64', 'bool', 'f32', 'f64', 'range<0,9>']
        small = routes(types[:4])
        self.check_open_storage(small, 'show', ['reserve', 'show'])
        self.check_storage_limit(small, routes(types))

    def test_integer_limits_apply_to_the_selected_body(self):
        # 128 is not an i8 operand. A refined u8 still accepts 128
        # in comparisons, but not as a stored value or a wrapping result.
        self.check_open_storage('''method small<P>(out?:word) ok = out err =
method refined<P>(out?:word) ok = out err =
method interval<P>(out?:word) ok = out err =
pub domain Count = 1..=99
fn safe():word => 9
bind small<i8> safe
bind refined<range<1,99>> safe
bind interval<Count> safe
fn compare<P:integer>(x:P):word => if x == 128 then 1 else 0
fn put<P:integer>():P => 128
pub fn narrow<P:integer>(x:P):word => compare(x) +% small<P>() +% reserve<Spare,P>()
pub fn allowed<P:integer>(x:P):word => compare(x) +% refined<P>() +% reserve<Grain,P>()
pub fn stored<P:integer>():word
  _ := put<P>()
  return refined<P>() +% reserve<Spare,P>()
pub fn wrapped<P:integer>(x:P):word
  _ := x +% 1
  return refined<P>() +% reserve<Spare,P>()
pub fn noWidth<P:integer>():word => P.bit_width +% interval<P>() +% reserve<Spare,P>()
fn price<P:integer>(x:P):word => compare(x)
fn price8(x:i8):word => 9
bind price<i8> price8
pub fn replaced<P:integer>(x:P):word => price(x) +% small<P>() +% reserve<Grain,P>()
''', 'Count, narrow, allowed, stored, wrapped, noWidth, replaced', ['reserve', 'allowed', 'replaced'])

    def test_nested_policy_calls_must_agree_on_the_selected_tuple(self):
        # later either overrides Price or needs a nonfaulting notify.
        # A sibling cannot use the default for that very same tuple,
        # regardless of which call introduces the Ticket first.
        self.check_open_storage('''resource Ticket id:word
pub record Price amount:word derive copy forget
pub policy proc notify<Q,S>(value?:word) ok = value err =
  call reserve<S,word> value ?
  drop value
  fault
end
fn safe():word => 9
bind notify<Price,Grain> safe
fn later<Q>():word
  t := Ticket(1)
  match try notify<Q,Grain>()
    ok(x) =>
      unpack t n
      return x +% n
    err =>
      unpack t id
      return id
bind later<Price> safe
pub fn first<Q>():word => notify<Q,Grain>() +% later<Q>()
pub fn last<Q>():word => later<Q>() +% notify<Q,Grain>()
pub fn distinct<Q>():word => notify<Q,Spare>() +% later<Q>()
''', 'Grain, Price, notify, first, last, distinct',
                                ['reserve', 'notify', 'distinct'], worker='discard', public_grain=True)

    def test_implicit_hook_does_not_propagate_a_call_fault(self):
        # Both workers depend on release_marker. Only the explicit
        # invocation can propagate its fault to a caller holding Ticket.
        self.check_open_storage('''pub resource Ticket id:word
opaque record Marker dispose via release_marker item:word
fn release_marker(x:word)
  note(x)
  fault()
fn implicit():word
  using cells := slots.init<Marker>(1)
  return 1
fn explicit():word
  release_marker(1)
  return 1
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Ticket,_,_> reserve
pub proc allowed<P>(item:P,value?:word) ok = value err =
  call implicit value ?
  drop value
  call choose<P,Grain,word> value ?
  return ok
end
pub proc blocked<P>(item:P,value?:word) ok = value err =
  call explicit value ?
  drop value
  call choose<P,Spare,word> value ?
  return ok
end
''', 'Ticket, allowed, blocked', ['reserve', 'choose', 'allowed'])

    def test_open_receiver_cannot_escape_both_float_overrides(self):
        # No floating receiver can reach the default's Grain storage.
        # The Spare default still has a legal double-precision caller.
        self.check_open_storage('''fn bypass():word => 19
fn relay<T>():word => reserve<Grain,T>()
bind relay<f32> bypass
bind relay<f64> bypass
fn alternate<T>():word => reserve<Spare,T>()
bind alternate<f32> bypass
pub fn forward<P:float>():word => relay<P>()
pub fn selected<P:float>():word => alternate<P>()
''', 'forward, selected', ['reserve', 'alternate', 'selected'], worker='discard')

    def test_open_receiver_respects_exact_overrides_and_repeated_parameters(self):
        # Choosing Choice fixes both occurrences of P in same, so the exact
        # override wins. In either, T can still differ from the receiver.
        self.check_open_storage('''pub record Choice derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
fn bypass():word => 19
bind choose<Choice,_,_> reserve
bind choose<Choice,Grain,Choice> bypass
bind choose<Choice,Spare,word> bypass
fn relay<X,Y,Z>():word => choose<Y,Z,X>()
pub fn forward<P>():word => relay<word,P,Grain>()
pub fn same<P>():word => relay<P,P,Grain>()
pub fn either<P,T>():word => relay<T,P,Grain>()
pub fn plain<P>():word => relay<Grain,P,word>()
pub fn overridden<P>():word => relay<word,P,Spare>()
pub fn hidden<P>():word => relay<u8,P,Spare>()
''', 'Choice, forward, same, either, plain, overridden',
                                ['reserve', 'choose', 'relay', 'forward', 'either'])

    def test_open_family_infers_storage_from_associated_types(self):
        # The receiver stores neither parameter. Its second parameter is
        # determined by the first associated type and reaches reserve.
        self.check_open_storage('''pub record Policy<X,Y> code:word derive copy forget
interface Store<First,Second>
  fn prepare(self:&Self):word
fn allocate<X,Y>(p:&Policy<X,Y>):word => reserve<Y,X>()
impl<A,B> Store<B,A> for Policy<A,B>
  prepare = allocate
pub fn forward<P>(p:&P):word => Store.prepare<P,Grain,Spare>(p)
pub fn plain<P>(p:&P):word => Store.prepare<P,word,Grain>(p)
pub fn hidden<P>(p:&P):word => Store.prepare<P,Spare,word>(p)
''', 'Policy, forward, plain', ['reserve', 'allocate', 'Store_prepare', 'forward'])

    def test_open_family_bounds_acyclic_associated_type_expansion(self):
        # Both associated types must equal Policy<X...>. This forces
        # Ti = Duo<Ti+1,Ti+1> down to Grain, without a recursive call.
        def routes(depth):
            params = ','.join(f'X{i}' for i in range(depth + 1))
            types = ','.join(f'T{i}' for i in range(depth + 1))
            pairs = ','.join(f'Duo<T{i},T{i}>' for i in range(1, depth + 1))
            return f'''record Duo<L,R> item:L
pub record Policy<{params}> code:word derive copy forget
interface Store<First,Second>
  fn prepare(self:&Self):word
fn allocate<{params}>(p:&Policy<{params}>):word => reserve<X0,word>()
impl<{params}> Store<Policy<{params}>,Policy<{params}>> for Policy<{params}>
  prepare = allocate
pub fn forward<P,{types}>(p:&P):word => Store.prepare<P,Policy<{types}>,Policy<{pairs},Grain>>(p)
'''

        small = routes(3)
        self.check_open_storage(small, 'Policy, forward', ['reserve', 'allocate', 'Store_prepare', 'forward'])
        self.check_storage_limit(small, routes(16))

    def test_recursive_permutations_select_each_reachable_receiver(self):
        # Rotation and swap generate 8! orderings. Only the receiver
        # reaches choose. No application can store the phantom Spare.
        self.check_open_storage('''pub record Choice derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Choice,_,_> reserve
pub fn forward<A,B,C,D,E,F,G,H>(n:word):word
  if n == 0
    return choose<A,Grain,Spare>()
  if n == 1
    return forward<B,C,D,E,F,G,H,A>(0)
  return forward<B,A,C,D,E,F,G,H>(n - 1)
''', 'Choice, forward', ['reserve', 'choose', 'forward'])

    def test_rotated_residents_share_a_fault_not_a_tuple(self):
        # All eight residents are live across panic and the recursive
        # calls. Their disposal does not depend on their order.
        places = ''.join(f'  using xs{t} := slots.init<{t}>(1)\n' for t in 'ABCDEFGH')
        self.check_open_storage(f'''pub record Choice derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Choice,_,_> reserve
proc panic(out?:word) ok = out err =
  fault
end
pub fn forward<A,B,C,D,E,F,G,H>(n:word):word
{places}  if n == 0
    return panic() +% choose<A,Grain,word>()
  if n == 1
    return forward<B,C,D,E,F,G,H,A>(0)
  return forward<B,A,C,D,E,F,G,H>(n - 1)
''', 'Choice, forward', ['reserve', 'choose', 'forward'])

    def test_fixed_policy_receivers_project_through_generic_helpers(self):
        # A fresh receiver can skip the default, but word and an integer
        # parameter cannot. The rotation never changes what fee stores.
        self.check_open_storage('''pub policy fn fee<R,A,B,C,D,E,F,G,H>():word => reserve<Grain,A>()
fn relay<R,A,B,C,D,E,F,G,H>():word => fee<R,A,B,C,D,E,F,G,H>()
pub fn forward<T:integer,A,B,C,D,E,F,G,H>(n:word):word
  if n == 0
    return fee<word,A,B,C,D,E,F,G,H>() +% relay<T,A,B,C,D,E,F,G,H>()
  if n == 1
    return forward<T,B,C,D,E,F,G,H,A>(0)
  return forward<T,B,A,C,D,E,F,G,H>(n - 1)
''', 'forward', ['reserve', 'fee', 'relay', 'forward'])

    def test_repeated_calls_share_one_receiver_obligation(self):
        calls = '  _ := fee<Q>()\n' * 256
        self.check_open_storage(f'''pub policy fn fee<Q>():word => 7
pub fn forward<Q>():word
{calls}  return reserve<Grain,Q>()
''', 'forward', ['reserve', 'forward'])

    def test_policy_receiver_bound_forces_its_own_default(self):
        # The caller and relay are unbounded. The declaration of fee
        # prevents any permutation from selecting a client-owned receiver.
        _prices(self.new, '''opaque record Grain dispose via close item:word
fn close(x:word)
  return
fn reserve<S,T>():word
  let cells:slots<S>
  slots.init cells 1 ?
  drop cells
  return 19
pub policy fn fee<R:integer,A,B,C,D,E,F,G,H>():word => reserve<Grain,A>()
fn relay<R,A,B,C,D,E,F,G,H>():word => fee<R,A,B,C,D,E,F,G,H>()
pub fn forward<T,A,B,C,D,E,F,G,H>(n:word):word
  if n == 0
    return relay<T,A,B,C,D,E,F,G,H>()
  if n == 1
    return forward<T,B,C,D,E,F,G,H,A>(0)
  return forward<T,B,A,C,D,E,F,G,H>(n - 1)
''', 'pub import prices (forward)\n')
        supplier = self.new / 'prices'
        data = subprocess.check_output([
            sys.executable, '-B', '-m', 'core.tools.packages.show', 'close', '--project', supplier,
            '--callers', '--json'], cwd=ROOT)
        self.assertIn('prices@1/lib.vive::reserve', [c['procedure'] for c in json.loads(data)['callers']])

    def test_open_storage_bounds_correlated_receiver_choices(self):
        # Each receiver chooses independently, but every sibling observes
        # the same tuple. At width 11 its 2**11 solutions have 34 nodes each.
        def routes(width):
            names = [f'X{i}' for i in range(width)]
            params = ','.join(names)
            product = ','.join(f'Duo<{x},{x}>' for x in names)
            calls = '\n'.join(f'  _ := choose<{x},Grain,Policy<{product}>>()' for x in names)
            return f'''pub record Choice derive copy forget
pub record Other derive copy forget
record Duo<L,R> code:word derive copy forget
pub record Policy<{params}> code:word derive copy forget
method choose<P,S,T>(out?:word) ok = out err =
bind choose<Choice,_,_> reserve
bind choose<Other,_,_> reserve
interface Store<Item>
  fn prepare(self:&Self):word
fn allocate<{params}>(p:&Policy<{params}>):word
{calls}
  return 19
impl<{params}> Store<word> for Policy<{params}>
  prepare = allocate
pub fn forward<P>(p:&P):word => Store.prepare<P,word>(p)
'''

        small = routes(3)
        self.check_open_storage(small, 'Choice, Other, Policy, forward',
                                ['reserve', 'choose', 'allocate', 'Store_prepare', 'forward'])
        self.check_storage_limit(small, routes(11))

    def check_storage_limit(self, small, large):
        source = self.new / 'prices/lib.vive'
        source.write_text(source.read_text().replace(small, large))
        archive = self.new / 'large.vpkg'
        self.driver('pack', 'cache', '--body', '*', '-o', archive, root=self.new)
        for old, new in ((self.old, self.new), (self.old / 'shop.vpkg', archive)):
            with self.subTest(project=new), self.assertRaisesRegex(ValueError, 'open family cleanup search'):
                review(old, new)

    def test_recursive_open_family_requires_a_finite_cleanup_search(self):
        # Each concrete policy peels a child. Across *all* possible policies
        # the associated type can grow without bound despite that progress.
        for root, fee in ((self.old, 1), (self.new, 2)):
            _prices(root, f'''opaque record Grain dispose via close item:word
extern c fn note(x:word) = grain_release
fn close(x:word)
  note(x +% {fee})
record Box<X> code:word derive copy forget
pub record Policy<X,Y> child:Y
interface Store<First>
  fn prepare(self:&Self):word
fn allocate<X,Y>(p:&Policy<X,Y>):word
  let cells:slots<X>
  slots.init cells 1 ?
  drop cells
  return Store.prepare<Y,X>(&p.child)
impl<A,B> Store<A> for Policy<A,B>
  prepare = allocate
pub fn forward<P>(p:&P):word => Store.prepare<P,Grain>(p)
''', 'pub import prices (Policy, forward)\n')
            with (root / 'prices/vive.toml').open('a') as manifest:
                manifest.write('[native]\ntrust=["prices@1/lib.vive"]\n')
        report = review(self.old, self.new)
        self.assertEqual(report['changed_workers'], ['prices@1/lib.vive::close'])
        source = self.new / 'prices/lib.vive'
        source.write_text(source.read_text().replace('prepare<Y,X>', 'prepare<Y,Box<X>>'))
        with self.assertRaisesRegex(ValueError, 'open family cleanup search'):
            review(self.old, self.new)

    def test_resident_adapter_keeps_the_exact_storage_override(self):
        for root, fee in ((self.old, 1), (self.new, 2)):
            _prices(root, f'''opaque record Grain dispose via close item:word
extern c fn note(x:word) = grain_release
fn close(x:word)
  note(x +% {fee})
fn reserve<S,T>():word
  let fixed:slots<S>
  slots.init fixed 1 ?
  drop fixed
  return 19
fn stamp<T>(edit x:T)
  _ := reserve<Grain,T>()
fn bypass():word => 19
bind reserve<Grain,word> bypass
pub fn forward():word
  rows:word[1] := [9]
  edit.call stamp rows 0 ?
  return rows[0]
''', 'pub import prices (forward)\n')
            with (root / 'prices/vive.toml').open('a') as manifest:
                manifest.write('[native]\ntrust=["prices@1/lib.vive"]\n')
        self.assertEqual(review(self.old / 'prices', self.new / 'prices')['changed_workers'],
                         ['prices@1/lib.vive::close'])
        self.assertEqual(review(self.old, self.new)['changed_workers'], [])

    def test_reexported_type_tracks_only_its_inherent_workers(self):
        for root, extra in ((self.old, ''), (self.new, ' +% 1')):
            _prices(root, 'pub record Box n:word derive copy forget\n'
                    f'pub fn Box_read(row:Box):word => row.n{extra}\n'
                    'pub record Other n:word derive copy forget\n'
                    f'pub fn Other_read(row:Other):word => row.n{extra}\n',
                    'pub import prices (Box as Item)\n')
        report = review(self.old, self.new)
        self.assertEqual(report['changed_workers'], ['prices@1/lib.vive::Box_read'])

    def test_reexported_table_column_tracks_the_selected_worker(self):
        for root, value in ((self.old, 9), (self.new, 7)):
            _prices(root, f'pub table Price\n  columns amount:u16 fee:u8\n  {value} 3\n'
                    f'pub table Unused u8\n  {value}\n', 'pub import prices (Price as Rate)\n')
        report = review(self.old, self.new)
        self.assertEqual(list(report['changed_contracts']), ['Rate::amount'])
        self.assertEqual(report['changed_workers'], ['prices@1/lib.vive::Price.amount'])

    def test_reexported_slice_effects_use_the_principal_worker(self):
        for root, write in ((self.old, ''), (self.new, '  child[0] = n\n')):
            _prices(root, 'pub fn quantity(edit child:mutslice<word>, n:word=7):word\n'
                    f'{write}  return n\n', 'pub import prices (quantity as amount)\n')
        report = review(self.old, self.new)
        self.assertEqual(list(report['changed_effects']), ['amount'])
        self.assertEqual(report['changed_effects']['amount']['during']['writes'], {'before': 0, 'after': 1})
        # The extra write also introduces a private exchange helper.
        self.assertIn('prices@1/lib.vive::quantity', report['changed_workers'])
        self.assertIn('prices@1/lib.vive::quantity', report['affected_callers'])


if __name__ == '__main__':
    unittest.main()
