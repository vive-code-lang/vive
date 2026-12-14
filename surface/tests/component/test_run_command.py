"""Reference execution and publication of fixed-input programs."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
CALLS = ROOT / 'surface/spec/examples/observations.vive'


def serve(requests):
    batch = "".join(json.dumps(r) + "\n" for r in requests)
    lines = subprocess.check_output([ROOT / "vive", "serve"], text=True, input=batch)
    return [json.loads(line) for line in lines.splitlines()]


class RunCommand(unittest.TestCase):
    def test_inline_scalars_keep_imports_edits_and_both_exits(self):
        with tempfile.TemporaryDirectory() as cwd:
            source, caller, program = (Path(cwd) / n for n in ('change.vive', 'caller.vive', 'call'))
            source.with_name('choice.vive').write_text("""import std.result (Result)
pub fn pick(n:i16, b:bool):Result<i16,i16>
  if b
    return Result.Ok<i16,i16>(n)
  return Result.Err<i16,i16>(-7)
""")
            source.write_text("""import "choice.vive" as c (pick)
pub fn change(edit count:i16, b:bool) -> yes:i16 ! no:i16
  count = count +% 1
  match pick(count, b)?
    Ok(x) =>
      return x
    Err(e) =>
      fail e
""")
            for flag, status, words in [('true', 'ok', [2**64 - 2, 2**64 - 2, None]),
                                        ('false', 'err', [2**64 - 2, None, 2**64 - 7])]:
                args = [source, '--entry', 'change', '--inputs', '-3', flag]
                subprocess.check_output([ROOT / 'vive', 'emit-core', *args, '-o', caller])
                subprocess.check_output([ROOT / 'vive', 'build', *args, '-o', program])
                for cmd in ([program], [ROOT / 'vive', 'run', caller, '--observe']):
                    report = json.loads(subprocess.check_output(cmd))
                    self.assertEqual(report['status'], status)
                    self.assertEqual([r['word'] for r in report['rows']], words)

    def test_file_reexports_retain_the_defining_worker(self):
        with tempfile.TemporaryDirectory() as cwd:
            root = Path(cwd)
            (root / "digit.vive").write_text("""pub domain Digit = 0..=9
pub fn square(x:Digit):word
  return word(x) * word(x)
pub fn other():word
  return 7
""")
            (root / "middle.vive").write_text('pub import "digit.vive" (square as next, Digit as Count)\n')
            src = root / "root.vive"
            src.write_text('pub import "middle.vive" (next as choose, Count as Number)\n'
                           'pub fn bundle_entry_0(x:word):word\n  return x + 1\n')
            api = json.loads(subprocess.check_output([ROOT / "vive", "api", src]))
            roles = {f["name"]: f["frame"] for f in api["functions"]}
            self.assertEqual(set(roles), {"choose", "bundle_entry_0"})
            self.assertIn("x:Number", roles["choose"])
            args = [src, "--entry", "choose", "--inputs", "5"]
            self.assertEqual(json.loads(subprocess.check_output([ROOT / "vive", "run", *args]))["result"], 25)
            caller = root / "bound.vive"
            subprocess.check_output([ROOT / "vive", "emit-core", *args, "-o", caller])
            self.assertEqual(json.loads(subprocess.check_output([ROOT / "vive", "run", caller, "--observe"]))
                             ["rows"][0]["word"], 25)
            libdir = root / "library"
            subprocess.check_output([ROOT / "vive", "build-lib", src, "--entries", "choose", "bundle_entry_0",
                                     "-o", libdir])

            class Result(ctypes.Structure):
                _fields_ = [("ok", ctypes.c_bool), ("value", ctypes.c_uint64)]

            lib = ctypes.CDLL(str(libdir / "libvive.so"))
            for fn, expected in ((lib.vive_choose, 25), (lib.vive_bundle_entry_0, 6)):
                fn.restype = Result
                out = fn(ctypes.c_uint64(5))
                self.assertTrue(out.ok)
                self.assertEqual(out.value, expected)

            archive = root / "digits.vpkg"
            (root / "vive.toml").write_text('[package]\nlanguage="1"\nname="digits"\nversion="1"\nsources=["root.vive"]\n')
            subprocess.check_output([ROOT / "vive", "package", "pack", root, "--body", "*", "-o", archive])
            replay = root / 'digits.vir'
            subprocess.check_output([ROOT / 'vive', 'opt', 'repro', src, 'choose', '--out', replay])
            calls = [["run", target, "--entry", "choose", "--inputs", "10"] for target in (src, root, archive)]
            calls += [["run", src, "choose", "10"],
                      ["opt", "replay", replay, "choose", "--emit", "reference", "--", "10"],
                      ["opt", "probe", replay, "choose", "--", "10"]]
            for args in calls:
                bad = subprocess.run([ROOT / "vive", *args], capture_output=True, text=True)
                self.assertNotEqual(bad.returncode, 0)
                self.assertIn("outside Number (0..=9)", bad.stderr)

    def test_closed_main_keeps_its_rows_and_receipts(self):
        with tempfile.TemporaryDirectory() as cwd:
            program = Path(cwd) / 'service'
            subprocess.check_output([ROOT / 'vive', 'build', ROOT / 'core/examples/service.vive', '-o', program])
            result = json.loads(subprocess.check_output([program, '--lost-ack']))
            self.assertEqual(result['status'], 'ok')
            self.assertEqual([row['word'] for row in result['rows']], [713, 713, None])
            self.assertEqual(result['transaction']['applied'], 1)

    def test_transitive_overlay_is_local_to_one_build(self):
        with tempfile.TemporaryDirectory() as cwd:
            src = Path(cwd) / "entry.vive"
            provider = src.with_name("provider.vive")
            program = src.with_name("call")
            provider.write_text("pub fn adjust(v:word):word\n  return v + 1\n")
            src.with_name("via.vive").write_text('pub import "provider.vive" (adjust)\n')
            src.write_text('import "via.vive" (adjust)\npub fn run(n:word):word\n  return adjust(n)?\n')
            call = dict(operation="run", path=str(src), entry="run", inputs=[2], observationOnly=True)
            requests = [dict(call, files={str(provider): provider.read_text().replace("v + 1", "modul")}),
                        dict(call, operation="build", output=str(program),
                             files={"provider.vive": provider.read_text().replace("+ 1", "+ 8")}), call]
            out = subprocess.check_output([ROOT / "vive", "serve"], text=True,
                                          input="".join(json.dumps(r) + "\n" for r in requests))
            bad, built, original = map(json.loads, out.splitlines())
            self.assertEqual(Path(bad["error"]["diagnostic"]["source"]), provider)
            self.assertIn("modul", bad["error"]["diagnostic"]["message"])
            self.assertEqual(built["result"]["observation"]["status"], "built")
            self.assertEqual(json.loads(subprocess.check_output([program]))["rows"][0]["word"], 10)
            self.assertEqual(original["result"]["observation"]["result"], 3)

    def test_malformed_request_does_not_call_main(self):
        call = dict(operation="run", path="zero.vive", source="pub fn main():word\n  return 1\n")
        requests = [dict(call, inputs=7), dict(call, operation="emit-core", inputs=None),
                    dict(call, entry={"name": "other"}), call]
        invalid, null, selector, good = serve(requests)
        self.assertEqual([reply["error"]["diagnostic"]["code"] for reply in (invalid, null, selector)],
                         ["S_INPUT", "S_INPUT", "S_ENTRY"])
        self.assertEqual(good["result"]["observation"]["result"], 1)

    def test_malformed_query_does_not_select_the_whole_module(self):
        module = dict(path="functions.vive", source="pub fn a():word => 1\npub fn b():word => 2")
        for op, field in (("api", "functions"), ("signature", "signatures")):
            query = dict(module, operation=op)
            bad, selected, whole = serve([dict(query, entry=["a"]), dict(query, entry="a"), query])
            self.assertEqual(bad["error"]["diagnostic"]["code"], "S_ENTRY")
            self.assertEqual([f["name"] for f in selected["result"][field]], ["a"])
            self.assertEqual({f["name"] for f in whole["result"][field]}, {"a", "b"})

    def test_floating_calls_preserve_precision_and_payloads(self):
        with tempfile.TemporaryDirectory() as cwd:
            source = Path(cwd) / "pair.vive"
            source.write_text("pub fn pair(x:f32, y:f64) -> a:f32, b:f64\n  return x, y\n")
            args = [source, "--entry", "pair", "--inputs"]
            # Rounding through binary64 loses the last digit at this binary32 midpoint.
            for inputs, words in ((["1.0000000596046447753906250001", "-0.0"], [0x3f800001, 1 << 63]),
                                  (['[0e-100,"-0.0"]'], [0, 1 << 63]),
                                  (["bits:0xff800001", "bits:0x7ff123456789abcd"], [0xff800001, 0x7ff123456789abcd])):
                out = json.loads(subprocess.check_output([ROOT / "vive", "run", *args, *inputs]))
                self.assertEqual(out["result"], [f"bits:{n}" for n in words])
            program = Path(cwd) / "bits"
            subprocess.check_output([ROOT / "vive", "build", *args, *out["result"], "-o", program])
            self.assertEqual([r["word"] for r in json.loads(subprocess.check_output([program]))["rows"]], words)

    def test_emitted_loan_preserves_both_exits(self):
        with tempfile.TemporaryDirectory() as cwd:
            out = Path(cwd) / "skip.vive"
            subprocess.check_output([ROOT / "vive", "emit-core-export", CALLS, "--entry", "skip", "-o", out])
            for i, expected in [(1, dict(status="ok", result="hex:bb")),
                                (3, dict(status="err", result=None, error="hex:aabb"))]:
                reply = subprocess.check_output([ROOT / "vive", "run", out, "--entry", "skip",
                                                 "--inputs", "hex:aabb", str(i)])
                self.assertEqual(json.loads(reply), expected)

    def test_map_matches_the_callable_without_scratch(self):
        call = dict(operation="run", path=str(CALLS), entry="replace", inputs=["hex:01", 0], observationOnly=False)
        mapped, plain = (r["result"] for r in serve([call, dict(call, includeMap=False)]))
        self.assertTrue(mapped.pop("mappings"))
        self.assertEqual(plain, mapped)

        with tempfile.TemporaryDirectory() as cwd:
            maps = []
            for op in ("emit-core-export", "run"):
                path = Path(cwd) / (op + ".json")
                args = [] if op == "emit-core-export" else ["--inputs", "hex:01", "0"]
                env = dict(os.environ, TMPDIR=str(Path(cwd) / "missing"))
                subprocess.check_output([ROOT / "vive", op, CALLS, "--entry", "replace", *args, "--map", path],
                                        cwd=cwd, env=env)
                maps.append(json.loads(path.read_text()))
            self.assertTrue(maps[0]["mappings"])
            self.assertEqual(*maps)

    def test_file_project_and_packed_typed_values(self):
        with tempfile.TemporaryDirectory() as cwd:
            project = Path(cwd)
            source, archive = project / "entry.vive", project / "calls.vpkg"
            source.write_bytes(CALLS.read_bytes())
            (project / "vive.toml").write_text('[package]\nlanguage="1"\nname="calls"\nversion="1"\nsources=["entry.vive"]\n')
            subprocess.check_output([ROOT / "vive", "package", "pack", project, "--body", "*", "-o", archive])
            row = dict(count=str(2**64-1), temp="bits:4286578689", flags=[True, False])
            hit = dict(tag="Hit", payload=[row])
            for target in (source, project, archive):
                if target == archive:
                    source.unlink()

                def run(name, *inputs, code=0):
                    proc = subprocess.run([ROOT / "vive", "run", target, "--entry", name, "--inputs", *inputs],
                                          text=True, capture_output=True)
                    self.assertEqual(proc.returncode, code, proc.stderr)
                    return json.loads(proc.stdout)

                self.assertEqual(run("echo", json.dumps(hit)), dict(status="ok", result=hit))
                key = dict(row, count=0)
                self.assertEqual(run("pick", json.dumps([key, [row]])), dict(status="ok", result=hit))
                self.assertEqual(run("pick", json.dumps([key, []])),
                                 dict(status="ok", result=dict(tag="Miss", payload=[])))
                self.assertEqual(run("packet", "hex:0003616263", "0"),
                                 dict(status="ok", result="hex:616263", edits={"pos": 5}))
                self.assertEqual(run("packet", "hex:0004616263", "0"),
                                 dict(status="err", result=None, edits={"pos": 0}))
                self.assertEqual(run("tagged", "[[5,7],[5,7,9]]"), dict(status="ok", result="hex:050709"))
                self.assertEqual(run("tagged", "[[5,7],[]]"), dict(status="err", result=None, error="hex:0507"))
                self.assertEqual(run("suffix", "[[1,2,3,4],2]"), dict(status="ok", result=[3, 4]))
                self.assertEqual(run("suffix", "[[1,2,3,4],5]"), dict(status="err", result=None, error=[1, 2, 3, 4]))
                self.assertEqual(run("enabled", json.dumps(key)), dict(status="ok", result=True))
                self.assertEqual(run("enabled", json.dumps(row)), dict(status="err", result=None))
                changed = dict(row, flags=[False, True])
                self.assertEqual(run("row_flags", json.dumps([[row, changed], 1])), dict(status="ok", result=[False, True]))
                self.assertEqual(run("row_flags", json.dumps([[row, changed], 2])), dict(status="err", result=None))
                inputs = [[[1, 2, 3]], ["hex:aa", "hex:baad", "hex:"]]
                for i, value in enumerate(("hex:010203", "hex:baad", "hex:")):
                    self.assertEqual(run("marker", json.dumps([*inputs, i])), dict(status="ok", result=value))
                self.assertEqual(run("marker", json.dumps([*inputs, 3])), dict(status="err", result=None))
                for start, i, value in ((1, 0, "hex:040506"), (2, 0, "hex:070809"), (3, 0, "hex:070809")):
                    self.assertEqual(run("lookup", json.dumps(["hex:010203040506", [7, 8, 9], start, i])),
                                     dict(status="ok", result=value))
                self.assertEqual(run("flags", json.dumps([row, changed])), dict(status="ok", result=[False, True]))
                self.assertEqual(run("flags", json.dumps([key, changed])), dict(status="err", result=None, error=[True, False]))
                self.assertEqual(run("tail", json.dumps([[row, key, row], 1])),
                                 dict(status="ok", result=[key, [row]]))
                # The second object's Boolean byte is invalid. Reading
                # the first object still succeeds, and edits keep padding.
                self.assertEqual(run("score", "hex:01cc0201ffbb3344", "0"), dict(status="ok", result=258))
                self.assertEqual(run("initialize", "hex:ffcc3344ffbb3344", "1"),
                                 dict(status="err", result=None, mutableBytes=[[1, 204, 2, 1, 255, 187, 51, 68]]))
                self.assertEqual(run("cells", "hex:ffcc3344ffbb3344", "1", "2"),
                                 dict(status="ok", result="hex:ffbb3344", mutableBytes=[[1, 204, 2, 1, 255, 187, 51, 68]]))
                self.assertEqual(run("reset", '["-0.0",false]'),
                                 dict(status="ok", result=False, edits={"x": "bits:9223372036854775808"}))
                self.assertEqual(run("replace", "hex:0123", "1"),
                                 dict(status="ok", result=35, mutableBytes=[[42, 35]]))
                self.assertEqual(run("replace", "hex:0123", "9"),
                                 dict(status="err", result=None, error=11, mutableBytes=[[42, 35]]))
                self.assertEqual(run("write_then_fault", "hex:aa", code=1), dict(status="trap", mutableBytes=[[5]]))
                label = "a\0é🙂"
                self.assertEqual(run("mark", json.dumps({"labels": [label]}), "hex:aa", json.dumps(label, ensure_ascii=False)),
                                 dict(status="ok", result=True, mutableBytes=[[1]]))
                self.assertEqual(run("mark", '[{"labels":[]},"hex:aa",""]'),
                                 dict(status="err", result=None, mutableBytes=[[0]]))
                bad = subprocess.run([ROOT / "vive", "run", target, "--entry", "echo",
                                      "--inputs", '{"tag":"Unknown","payload":[]}'], capture_output=True, text=True)
                self.assertNotEqual(bad.returncode, 0)
                self.assertIn("entry.vive", bad.stderr)
                self.assertIn("Hit, Miss", bad.stderr)

    def test_positional_aggregates_and_scalar_carriers(self):
        def run(*args):
            return json.loads(subprocess.check_output([ROOT / 'vive', 'run', CALLS, *args]))

        row = dict(count=str(2**64-1), temp='bits:4286578689', flags=[True, False])
        hit = dict(tag='Hit', payload=[row])
        self.assertEqual(run('echo', json.dumps(hit)), dict(status='ok', result=hit))
        key = dict(row, count=0)
        self.assertEqual(run('pick', json.dumps(key), json.dumps([row])), dict(status='ok', result=hit))
        self.assertEqual(run('initialize', 'hex:ffcc3344', '0'),
                         dict(status='ok', result=258, mutableBytes=[[1, 204, 2, 1]]))
        self.assertEqual(run('packet', 'hex:ff0000ff', '1'),
                         dict(status='ok', result='hex:', edits={'pos': 3}))
        self.assertEqual(run('tail', json.dumps([row]), '0'), dict(status='ok', result=[row, []]))
        self.assertEqual(run('cells', 'hex:ffcc3344', '0', '1'),
                         dict(status='ok', result='hex:01cc0201', mutableBytes=[[1, 204, 2, 1]]))
        self.assertEqual(run('reset', '-0.0', 'false'),
                         dict(status='ok', result=0, edits={'x': 2**63}))
        escaped = json.dumps({'labels': ['🙂']})
        self.assertEqual(run('mark', escaped, 'hex:ff', '"🙂"'),
                         dict(status='ok', result=1, mutableBytes=[[1]]))

    def test_serve_joins_surrogate_pairs_in_host_text(self):
        r = dict(operation='run', path=str(CALLS), entry='mark',
                 inputs=[dict(labels=['🙂']), 'hex:aa', '🙂'])
        data = json.dumps(r, ensure_ascii=False)
        requests = [data.replace('🙂', spelling, 1) for spelling in (r'\ud83d\ude42', r'\\ud83d\\ude42')]
        replies = subprocess.check_output([ROOT / 'vive', 'serve'], text=True,
                                          input='\n'.join(requests) + '\n')
        for reply, match in zip(replies.splitlines(), [True, False], strict=True):
            self.assertEqual(json.loads(reply)['result']['observation'],
                             dict(status='ok', result=match, mutableBytes=[[int(match)]]))

    def test_sealed_case_can_be_observed_but_not_supplied(self):
        source = """pub sealed variant Permit = Granted units:word | Denied derive copy forget
pub record Envelope permit:Permit derive copy forget
pub fn issue():Envelope => Envelope(Permit.Granted(3))
pub fn inspect(p:&Envelope):word => 1
pub fn count(ps:Envelope[]):word => ps.len
pub fn spend(take e:Envelope):word
  unpack e p
  match p
    Granted(n) => return n
    Denied => return 0
"""
        envelope = {'permit': {'tag': 'Granted', 'payload': [3]}}
        requests = [dict(operation='run', path='permit.vive', source=source, entry=entry, inputs=inputs)
                    for entry, inputs in [('issue', []), ('spend', [envelope]),
                                          ('inspect', [envelope]), ('count', [[]])]]
        issued, *attempted = serve(requests)
        self.assertEqual(issued['result']['observation'], dict(status='ok', result=envelope))
        self.assertEqual([r['error']['diagnostic']['code'] for r in attempted], ['S_ENTRY'] * 3)

    def test_invalid_unused_slice_element(self):
        good = dict(count=0, temp="bits:0", flags=[True, False])
        requests = [
            dict(operation="run", path=str(CALLS), entry="pick",
                 inputs=[good, [good, dict(good, flags=[1, False])]]),
            dict(operation="run", path="count.vive", entry="count",
                 source="pub fn count(parts:bytes[]):word => parts.len\n", inputs=[["hex:", "hex:ag"]]),
        ]
        for field, reply in zip(["rows[1].flags[0]", "parts[1]"], serve(requests), strict=True):
            invalid = reply["error"]["diagnostic"]
            self.assertEqual(invalid["code"], "S_INPUT")
            self.assertIn(field, invalid["message"])

    def test_selected_backing_and_refusal_loan(self):
        source = """pub fn select(a:&u8[4], b:bytes, pick:bool) -> part:bytes@a|b ! previous:bytes@b
  on fail fail b
  guard b.len <= 4
  if pick return a[2..]
  return b
"""
        calls = [("hex:fe", True), ("hex:fe", False), ("hex:0001020304", True)]
        requests = [dict(operation="run", path="select.vive", entry="select", source=source,
                         inputs=[[0, 1, 171, 255], data, pick]) for data, pick in calls]
        self.assertEqual([r["result"]["observation"] for r in serve(requests)],
                         [dict(status="ok", result="hex:abff"), dict(status="ok", result="hex:fe"),
                          dict(status="err", result=None, error="hex:0001020304")])

    def test_whole_descriptor_loans(self):
        source = """pub fn at(items:u16[], i:word) -> value:&u16 ! rest:u16[]
  on fail fail items[..]
  return &items[i]

pub fn edit_tail(edit xs:mutview<u16>, i:word) -> part:mutview<u16> ! all:mutview<u16>
  on fail fail xs
  xs[0] = 42
  return xs[i..]

type BE16 = bytes<u16be>
pub fn packed(src:BE16) -> whole cells:BE16
  return src, src[..]
"""
        cases = [
            ("at", [[7, 13], 2], dict(status="err", result=None, error=[7, 13])),
            ("edit_tail", ["hex:01000200", 3], dict(status="err", result=None, error="hex:2a000200",
                                                     mutableBytes=[[42, 0, 2, 0]])),
            ("packed", ["hex:123456"], dict(status="ok", result=["hex:123456", "hex:1234"])),
        ]
        requests = [dict(operation="run", path="loan.vive", entry=fn, source=source, inputs=args)
                    for fn, args, _ in cases]
        self.assertEqual([r["result"]["observation"] for r in serve(requests)], [v for _, _, v in cases])

    def test_same_slot_loans_follow_the_declared_exit_order(self):
        source = """pub fn split(take src:mutbytes, n:word) -> src, tail:mutbytes@src ! src
  src[0] = 42
  tail = src[n..]

pub host Names labels:str[]
pub fn echo(take text:Names, take w:span, ok:bool) -> text, w ! w, text
  guard ok

pub fn chunks(take parts:bytes[], i:word) -> first:word, rest:bytes[]@parts, parts ! parts
  p := parts[i]
  head := p[0]
  rest = parts[i+1..]
  first = head
"""
        parts = ["hex:00ff", "hex:", "hex:a1"]
        names = {"labels": ["", "a\0🙂"]}
        words = "span:18446744073709551615,3"
        cases = [
            ("split", ["hex:0012", 1], dict(status="ok", result=["hex:2a12", "hex:12"], mutableBytes=[[42, 18]])),
            ("split", ["hex:0012", 3], dict(status="err", result=None, error="hex:2a12", mutableBytes=[[42, 18]])),
            ("echo", [names, words, True], dict(status="ok", result=[names, words])),
            ("echo", [names, words, False], dict(status="err", result=None, error=[words, names])),
            ("chunks", [parts, 0], dict(status="ok", result=[0, parts[1:], parts])),
            ("chunks", [parts, 1], dict(status="err", result=None, error=parts)),
        ]
        requests = [dict(operation="run", path="handback.vive", entry=entry, source=source, inputs=inputs)
                    for entry, inputs, _ in cases]
        for (entry, inputs, expected), reply in zip(cases, serve(requests), strict=True):
            with self.subTest(entry=entry, inputs=inputs):
                self.assertEqual(reply["result"]["observation"], expected)

    def test_partial_typed_element_is_a_binding_error(self):
        request = dict(operation="run", path=str(CALLS), entry="initialize", inputs=["hex:ffcc33", 0])
        error = serve([request])[0]["error"]["diagnostic"]
        self.assertEqual(error["code"], "S_INPUT")
        self.assertIn("4-byte", error["message"])

    def test_json_cannot_open_an_opaque_result(self):
        text = "pub opaque record Hidden value:word derive copy forget\npub fn make():Hidden\n  return Hidden(7)\n"
        request = dict(operation="run", path="hidden.vive", source=text, entry="make")
        error = serve([request])[0]["error"]["diagnostic"]
        self.assertEqual(error["line"], 2)
        self.assertIn("public copyable", error["message"])

    def test_compiler_failure_preserves_the_destination(self):
        with tempfile.TemporaryDirectory() as cwd:
            target = Path(cwd) / 'program'
            target.write_bytes(b'previous build')
            result = subprocess.run(
                [ROOT / 'vive', 'build', CALLS, '--entry', 'reset', '--inputs', '1', 'true', '-o', target],
                env=dict(os.environ, CC=str(Path(cwd) / 'missing')), capture_output=True)
            self.assertEqual(result.returncode, 3, result.stderr)
            self.assertEqual(target.read_bytes(), b'previous build')
            self.assertEqual(list(Path(cwd).iterdir()), [target])
