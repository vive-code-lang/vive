"""Check typed byte callers and replay a tagged result plus caller-visible edits."""
import ctypes as ct
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
MUTABLE = ROOT / 'surface/tests/libraries/mutable-bytes'
VIVE = ROOT / 'vive'


class Snapshot(ct.Structure):
    _fields_ = [('tag', ct.c_uint8), ('payload', ct.c_uint64), ('ready', ct.c_uint8)]


def native(root, entries):
    (root / 'vive.toml').write_text(f"""[package]
language = "1"
name = "byte_calls"
version = "1"
sources = ["source.vive"]

[dependencies]
std = {{ modules = ["result"] }}

[[exports]]
prefix = "vive_"
procedures = {json.dumps(list(entries))}
""")
    lib = root / 'calls.so'
    subprocess.run([VIVE, 'build', root, '--kind', 'shared', '-o', lib],
                   stdout=subprocess.DEVNULL, check=True)
    return ct.CDLL(str(lib))


class ByteCalls(unittest.TestCase):
    def project(self, source, **imports):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name, text in imports.items():
            (root / (name + '.vive')).write_text(text)
        path = root / 'source.vive'
        path.write_text(source)
        return path

    def rejects(self, path, reason):
        response = subprocess.run([VIVE, 'check', path], capture_output=True, text=True)
        self.assertNotEqual(response.returncode, 0)
        self.assertIn(reason, response.stderr)

    def signatures(self, path, apis):
        report = json.loads(subprocess.check_output([VIVE, 'signature', path]))
        entries = {f['name']: f for f in report['signatures']
                   if f['public'] and f['scope'] == 'local' and f['kind'] == 'logical'}
        self.assertEqual(entries.keys(), apis.keys())
        for name, api in apis.items():
            with self.subTest(entry=name):
                sig = entries[name]
                fn = api['functions'][name]
                params = [dict(name=n, type='mutbytes' if t == 'Bytes' else t, mode=fn['access'].get(n, 'read'))
                          for n, t in fn['parameters']]
                self.assertEqual(sig['parameters'], params)
                result = fn['result']
                if isinstance(result, dict):
                    result = 'Result<' + ','.join(result['Result']) + '>'
                self.assertEqual(sig['success'], [dict(name='', type=result)])

    def replay(self, path, lib, row):
        buf, final = row['initial_bytes'], row['final_bytes']
        args, entry = row['inputs'], row['entry']
        outcome = row['expected']
        ok = outcome['status'] == 'ok'
        result = None
        if ok:
            payload = [] if outcome['value'] is None else [outcome['value']]
            result = dict(tag=outcome['reply'], payload=payload)
        observed = subprocess.check_output([VIVE, 'run', path, '--entry', entry, '--inputs',
                                            'hex:' + bytes(buf).hex(), *map(str, args)])
        self.assertEqual(json.loads(observed), dict(status='ok' if ok else 'err',
                                                    result=result, mutableBytes=[list(final)]))

        data = (ct.c_uint8 * len(buf))(*buf)
        dest = Snapshot(99, 189, 0)
        call = getattr(lib, 'vive_' + entry)
        call.argtypes = [ct.c_void_p, ct.c_size_t] + [ct.c_uint64] * len(args) + [ct.POINTER(Snapshot)]
        call.restype = ct.c_bool
        self.assertEqual(call(data if buf else None, len(buf), *args, ct.byref(dest)), ok)
        self.assertEqual(bytes(data), bytes(final))
        self.assertEqual(dest.ready, int(ok))
        if ok:
            self.assertEqual(dest.tag, row['expected_words'][0])
            if outcome['value'] is not None:
                self.assertEqual(dest.payload, row['expected_words'][1])
        else:
            self.assertEqual((dest.tag, dest.payload), (99, 189))


class ReborrowClient(ByteCalls):
    source = (MUTABLE / 'client.vive').read_text()

    def client(self, source):
        return self.project(source, typed=(MUTABLE / 'typed.vive').read_text(),
                            reborrows=(MUTABLE / 'reborrows.vive').read_text())

    def check_client(self, source, cases):
        path = self.client(source)
        self.signatures(path, cases['api_literals'])
        lib = native(path.parent, cases['api_literals'])
        for row in cases['exact_reuse']['runtime']['original_rows'] + cases.get('seeded_reuse', []):
            with self.subTest(case=row['id']):
                self.replay(path, lib, row)
