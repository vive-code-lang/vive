"""Opaque vector ownership through a public edit wrapper and private closer."""
import ctypes
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from core.tests.integration.native_workers import load_workers
from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.native import Diagnostic, request
from surface.tools import context

HERE = Path(__file__).resolve().parents[1] / 'collections/typed'
CORE = Path(__file__).resolve().parents[3] / 'core'


class OpaqueModules(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        for name in ('bag', 'guarded', 'guarded_client'):
            shutil.copy(HERE / f'{name}.vive', self.work)
        self.library = self.work / 'guarded.vive'
        self.client = self.work / 'guarded_client.vive'
        self.text = self.client.read_text()

    def refused(self, source, reason, path=None):
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=path or self.client, source=source)
        self.assertIn(reason, caught.exception.message)

    def test_edit_and_cleanup_across_aliases(self):
        functions = context.inspect(self.client, 'run', dependencies=True)['functions']
        self.assertEqual(functions['guarded.vive::release']['calls'], ['guarded.vive::discard'])
        self.assertEqual(functions['guarded.vive::discard']['calls'], ['bag.vive::release'])
        cases = [Call('run', (63, 1), 63), Call('run', (7, 0), 7),
                 Call('run', (64, 1), None), Call('run', (5, 18), None)]
        check_calls(self.client, cases + [Call('run', (5, 1), None, deny=0),
                                          Call('run', (5, 0), None, deny=0)], CORE)
        probe = load_workers(CORE, os.getenv('CC', 'cc'), self.work, self.client, names=['run']).vive_run
        word = ctypes.c_uint64
        probe.argtypes = [word, word, ctypes.POINTER(word)]
        probe.restype = ctypes.c_bool
        for case in cases:
            out = word(99)
            self.assertEqual(probe(*case.args, ctypes.byref(out)), case.result is not None)
            self.assertEqual(out.value, 99 if case.result is None else case.result)

    def test_another_declaration_has_a_distinct_owner(self):
        other = self.work / 'other.vive'
        other.write_text(self.library.read_text().replace('module guarded', 'module other'))
        self.refused(self.text.replace('guarded as second', 'other as second'), 'second.Numbers')
        self.library.write_text(self.library.read_text().replace('pub resource', 'resource'))
        self.refused(self.text, 'v.Numbers')

    def test_public_operations_do_not_expose_host_storage(self):
        api = request('api', path=self.library)
        names = {op['name'] for op in api['functions']}
        self.assertEqual(names, {'acquire', 'push', 'pop', 'release'})
        self.assertNotIn('buffer', str(api))
        for name in names:
            result = subprocess.run([CORE / '.lake/build/bin/nativeC', 'export', self.library,
                                     name, 'vive_entry'], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn('no inline host layout', result.stderr)

    def test_issued_prices_preserve_opaque_storage_through_a_public_relay(self):
        wallet = """record Purse metal:u8 derive copy forget
pub opaque record Wallet read count:word secret:Purse derive copy forget
type WalletRef = Wallet
codes Rates = Low=3 High=5
pub family Make name static fee
  pub fn name(box:&WalletRef):word
    purse := box.secret
    return word(purse.metal) +% fee
instantiate Make(price,Rates::Low)
pub fn make():Wallet => Wallet(2,Purse(7))
fn relay(box:&Wallet):word => price(&box)
pub fn cost(box:&Wallet):word => relay(&box)
"""
        buyer = """import lib (Wallet, cost, make)
family Count name
  fn name(box:&Wallet):word => box.count
instantiate Count inspect
pub fn read():word
  box := make()
  return cost(&box) +% inspect(&box)
"""
        files = {"lib.vive": wallet}
        call = dict(path="app.vive", source="pub " + buyer, files=files)
        api = request("api", **call)
        self.assertNotIn("secret", str(api))
        self.assertNotIn("metal", str(api))
        self.assertEqual([f["name"] for f in api["nominals"][0]["fields"]], ["count"])
        opened = wallet.replace("box:&WalletRef", "box(..):&WalletRef").replace("box.secret", "secret")
        for impl, result in ((wallet, 12), (opened, 12), (opened.replace("secret", "coins"), 12),
                             (wallet.replace("Rates::Low", "Rates::High"), 14)):
            files["lib.vive"] = impl
            self.assertEqual(request("run", entry="read", **call)["observation"]["result"], result)
            self.assertEqual(request("api", **call), api)

    def test_the_buyer_can_issue_a_private_worker_on_its_own_opaque_storage(self):
        provider = """pub family Make name T static price
  fn name(box:&T):word => 7 +% price
"""
        source = """import lib (Make)
pub opaque record Wallet coins:u8 derive copy forget
pub opaque record Vault coins:u8 derive copy forget
codes Fees = Small=3
instantiate Make(internal,Wallet,Fees::Small)
pub fn read():word
  box := Wallet(7)
  return internal(&box)
"""
        call = dict(path="app.vive", entry="read", files={"lib.vive": provider})
        base = request("api", source=source, **call)
        self.assertNotIn("internal", str(base))
        changed = source.replace("Small=3", "Small=4")
        other = source.replace(",Wallet,", ",Vault,").replace("Wallet(7)", "Vault(7)")
        for edited, result in ((source, 10), (changed, 11), (other, 10)):
            self.assertEqual(request("run", source=edited, **call)["observation"]["result"], result)
            self.assertEqual(request("api", source=edited, **call), base)

    def test_an_issued_product_can_also_be_stored_in_an_opaque_record(self):
        source = """pub family Make name
  record name left right:word derive copy forget
instantiate Make Pair
pub opaque record Wallet hidden:Pair derive copy forget
pub fn read():word
  wallet := Wallet(Pair(3,8))
  row := VALUE
  return wallet.hidden.left +% row.FIELD
"""
        for value in ("wallet.hidden", "Pair(3,8)"):
            offers = []
            for name, result in (("left", 6), ("right", 11)):
                text = source.replace("VALUE", value).replace("FIELD", name)
                call = dict(path="app.vive", entry="read", source=text)
                self.assertEqual(request("run", **call)["observation"]["result"], result)
                offer = request("api", **call)
                self.assertNotIn("hidden", str(offer))
                inline = text.replace(f"  row := {value}\n", "").replace("row.", f"({value}).")
                self.assertEqual(request("api", **dict(call, source=inline)), offer)
                offers.append(offer)
            self.assertEqual(*offers)

    def test_the_closer_is_private_and_consumes_both_exits(self):
        self.refused(self.text.replace('v.release', 'v.discard'), 'v.discard')
        body = self.library.read_text()
        self.refused(body.replace('invoke discard', 'invoke absent'), 'absent', self.library)
        self.refused(body.replace('  unpack numbers inner', '  fail\n  unpack numbers inner'),
                     'must be vacant', self.library)
        release = '\n  invoke v.release numbers either'
        self.refused(self.text.replace(release, ''), 'must be vacant')
        self.refused(self.text.replace(release, release * 2), 'not definitely live')

    def test_foreign_bindings_cannot_bypass_the_owner(self):
        for frame in ('forge(n:word):v.Numbers', 'finish(take n:v.Numbers)', 'alter(edit n:v.Numbers)'):
            for visibility in ('', 'pub '):
                with self.subTest(frame=frame, visibility=visibility):
                    native = f'{visibility}extern c fn {frame} = host_operation'
                    self.refused(self.text + '\n' + native + '\n', 'constructible in the declaring module')

    def test_clients_cannot_pack_unpack_or_mutate_the_private_payload(self):
        for declaration in [
            'fn forge(take inner:bag.Numbers) -> n:v.Numbers\n  pack n inner',
            'fn finish(take n:v.Numbers)\n  let raw:bag.Numbers\n  unpack n raw\n  bag.release(move raw)',
            'fn alter(edit n:v.Numbers,item:bag.Item)\n  bag.push(edit n.inner,item)',
        ]:
            for visibility in ('', 'pub '):
                with self.subTest(declaration=visibility + declaration):
                    self.refused('import bag\n' + self.text + '\n' + visibility + declaration + '\n',
                                 'private to its module')
        self.refused(self.text + '\nfn fake():v.Numbers => v.Numbers(0)\n', 'v.Numbers')


if __name__ == '__main__':
    unittest.main()
