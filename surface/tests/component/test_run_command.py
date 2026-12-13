"""Reference execution and publication of fixed-input programs."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
SUM = ROOT / 'surface/spec/examples/sum.vive'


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

    def test_malformed_argument_points_to_its_position(self):
        source = ROOT / 'surface/tests/records/outcomes/public/packets.vive'
        bad = subprocess.run([ROOT / 'vive', 'run', source, '--entry', 'make_result',
                              '--inputs', '7', 'True'], capture_output=True)
        self.assertEqual(bad.returncode, 2)
        d = json.loads(bad.stderr)['diagnostic']
        self.assertEqual(d['code'], 'S_INPUT')
        self.assertIn('argument 2', d['message'])

    def test_unsaved_provider_is_local_to_each_call_and_build(self):
        modules = ROOT / 'core/tests/integration/typed_modules'
        files = {'refuse.vive': 'fn utf8_validate(edit src:bytes) -> valid:word ! valid:word, error:word\n'
                                '  valid = src.len\n  return\n'}
        mixed = dict(path=str(modules / 'selected.vive'), providerFiles=[str(modules / 'refuse.vive')])
        call = dict(mixed, operation='run', entry='valid', inputs=['hex:41'], observationOnly=True,
                    source='module mixed; import std.utf8; pub valid(view src:Bytes) -> Bool => utf8.valid(src);')
        with tempfile.TemporaryDirectory() as cwd:
            program = Path(cwd) / 'present'
            build = dict(mixed, operation='build', entry='present', inputs=[7], files=files, output=str(program))
            requests = [dict(call, files=files), build, call]
            out = subprocess.check_output([ROOT / 'vive', 'serve'], text=True,
                                          input=''.join(json.dumps(r) + '\n' for r in requests))
            edited, built, saved = (json.loads(line)['result']['observation'] for line in out.splitlines())
            self.assertEqual((edited['value'], built['status'], saved['value']), (True, 'built', False))
            self.assertEqual(json.loads(subprocess.check_output([program]))['rows'][0]['word'], 8)

    def test_frame_build_reads_an_edited_transitive_value_module(self):
        source = ROOT / 'core/tests/integration/tooling/entry.vive'
        arithmetic = 'module arithmetic; pub domain Word = word; pub increment(x:Word) -> Word => x +% 8;'
        with tempfile.TemporaryDirectory() as cwd:
            program = Path(cwd) / 'call'
            request = dict(operation='build', path=str(source), entry='compute', inputs=[0],
                           files={'arithmetic.vive': arithmetic}, output=str(program))
            subprocess.check_output([ROOT / 'vive', 'request'], text=True, input=json.dumps(request))
            self.assertEqual(json.loads(subprocess.check_output([program]))['rows'][0]['word'], 8)

    def test_closed_main_keeps_its_rows_and_receipts(self):
        with tempfile.TemporaryDirectory() as cwd:
            program = Path(cwd) / 'service'
            subprocess.check_output([ROOT / 'vive', 'build', ROOT / 'core/examples/service.vive', '-o', program])
            result = json.loads(subprocess.check_output([program, '--lost-ack']))
            self.assertEqual(result['status'], 'ok')
            self.assertEqual([row['word'] for row in result['rows']], [713, 713, None])
            self.assertEqual(result['transaction']['applied'], 1)

    def test_import_diagnostic_reads_the_unsaved_token(self):
        source = ROOT / 'core/tests/integration/tooling/entry.vive'
        dep = source.with_name('arithmetic.vive')
        check = dict(operation='check', path=str(source))
        requests = [dict(check, files={path: 'modul arithmetic;'}) for path in (str(dep), './arithmetic.vive')]
        out = subprocess.check_output([ROOT / 'vive', 'serve'], text=True,
                                      input=''.join(json.dumps(r) + '\n' for r in requests))
        errors = [json.loads(line)['error']['token'] for line in out.splitlines()]
        self.assertEqual(errors, ['modul', 'modul'])

    def test_malformed_request_does_not_call_main(self):
        for text in ('module zero; pub main() -> Bool { return true; }',
                     'proc main(value?:word) ok = value err =\n  set value 1\n  return ok\nend\n'):
            call = dict(operation='run', path='zero.vive', source=text, observationOnly=True)
            requests = [dict(call, inputs=7), dict(call, operation='emit-core', inputs=None),
                        dict(call, entry={'name': 'other'}), call]
            out = subprocess.check_output([ROOT / 'vive', 'serve'],
                                          input=''.join(json.dumps(r) + '\n' for r in requests), text=True)
            invalid, null, selector, good = map(json.loads, out.splitlines())
            for reply in (invalid, null):
                self.assertEqual(reply['error']['diagnostic']['code'], 'S_INPUT')
            self.assertEqual(selector['error']['diagnostic']['code'], 'S_ENTRY')
            self.assertEqual(good['result']['observation']['status'], 'ok')

    def test_floating_calls_preserve_precision_and_payloads(self):
        with tempfile.TemporaryDirectory() as cwd:
            program = Path(cwd) / 'sqrt'
            subprocess.check_output([ROOT / 'vive', 'build', ROOT / 'core/spec/examples/sqrt-zero.vive',
                                     '--opt', '0', '-o', program])
            self.assertEqual(json.loads(subprocess.check_output([program]))['rows'][0]['word'], 1 << 63)
            source = Path(cwd) / 'pair.vive'
            source.write_text('fn pair(x:f32, y:f64) -> a:f32, b:f64\n  return x, y\n')
            run = [ROOT / 'vive', 'run', source, '--entry', 'pair', '--inputs']
            # Just above the binary32 midpoint. Rounding through binary64 loses the last digit.
            out = json.loads(subprocess.check_output([*run, '1.0000000596046447753906250001', '-0.0']))
            self.assertEqual(out['result'], [0x3f800001, 1 << 63])
            out = json.loads(subprocess.check_output([*run, '[0e-100, "-0.0"]']))
            self.assertEqual(out['result'], [0, 1 << 63])
            out = json.loads(subprocess.check_output([*run, 'bits:0xff800001', 'bits:0x7ff123456789abcd']))
            self.assertEqual(out['result'], [0xff800001, 0x7ff123456789abcd])
            for bad in ('bits:4294967296', '-'):
                self.assertEqual(subprocess.run([*run, bad, '1'], capture_output=True).returncode, 2)

            (Path(cwd) / 'vive.toml').write_text('[package]\nlanguage="1"\nname="floats"\nversion="1"\n'
                                                 '[[module]]\nname="floats"\ncore=["pair.vive"]\n')
            out = json.loads(subprocess.check_output([
                ROOT / 'vive', 'surface', 'run', cwd, '--inputs', '-1.0000000596046447753906250001e0',
                '-0.0e+3', '--entry', 'floats.pair']))
            self.assertEqual(out['result'], [0xbf800001, 1 << 63])

    def test_reference_with_no_scratch_directory(self):
        with tempfile.TemporaryDirectory() as cwd:
            env = dict(os.environ, TMPDIR=str(Path(cwd) / 'missing'))
            for source, entry, inputs, value in (
                (SUM, 'sum_to', ['11'], 66),
                (ROOT / 'examples/stdlib/search.vive', 'run', ['span:1,3,6', '3'],
                 {'tag': 'Bounds', 'payload': [1, 2]}),
            ):
                out = subprocess.check_output(
                    [ROOT / 'vive', 'run', source, '--entry', entry, '--inputs', *inputs],
                    cwd=cwd, env=env)
                self.assertEqual(json.loads(out), dict(status='ok', value=value))

    def test_run_map_matches_the_bound_main_or_callable_frame(self):
        borrowed = ROOT / 'core/spec/examples/borrowed-fields.vive'
        with tempfile.TemporaryDirectory() as cwd:
            for source, entry, inputs, emit in (
                (SUM, 'sum_to', ['10'], 'emit-core'),
                (borrowed, 'field_pair', ['hex:000100000000', '0'], 'emit-core-export'),
            ):
                maps = []
                for op in (emit, 'run'):
                    path = Path(cwd) / (op + '.json')
                    args = [] if op == 'emit-core-export' else ['--inputs', *inputs]
                    subprocess.check_output([ROOT / 'vive', op, source, '--entry', entry, *args, '--map', path])
                    maps.append(json.loads(path.read_text()))
                self.assertTrue(maps[0]['mappings'])
                self.assertEqual(*maps)

    def test_framed_archive_calls_keep_edits_on_both_exits(self):
        with tempfile.TemporaryDirectory() as cwd:
            root = Path(cwd)
            source = root / 'bytes.vive'
            source.write_text('module edits;\n'
                              'pub fn replace(edit b:mutbytes, n:word) -> y:word { b[0]=42; y=b[n]; }')
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="edits"\nversion="1"\n'
                                           '[[module]]\nname="edits"\nsurface=["bytes.vive"]\n')
            archive = root / 'edits.vpkg'
            subprocess.check_output([ROOT / 'vive', 'package', 'pack', root, '--body', '*', '-o', archive])
            source.unlink()
            call = [ROOT / 'vive', 'surface', 'run', archive, '--entry', 'edits.replace', '--inputs', 'hex:010203']
            for index, status, value in [('1', 'ok', 2), ('9', 'err', None)]:
                out = json.loads(subprocess.check_output([*call, index]))
                self.assertEqual(out, dict(status=status, value=value, result=value, mutableBytes=[[42, 2, 3]]))
            bad = subprocess.run(call, capture_output=True)
            self.assertEqual(bad.returncode, 2, bad.stderr)
            self.assertIn('edits.replace(b, n)', json.loads(bad.stderr)['diagnostic']['message'])

    def test_calling_an_owner_factory_reports_its_declaration(self):
        with tempfile.TemporaryDirectory() as cwd:
            root = Path(cwd)
            source = root / 'factory.vive'
            source.write_text('module factory; import std.vector as v;\n'
                              'pub create(n:v.Count)->Result[v.Vector,v.Refused] => v.init(n);')
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="creator"\nversion="1"\n'
                                           '[dependencies]\nstd={modules="std.vector"}\n'
                                           '[[module]]\nname="factory"\nsurface=["factory.vive"]\n')
            for target, name in ((source, 'create'), (root, 'factory.create')):
                call = subprocess.run([ROOT / 'vive', 'surface', 'run', target,
                                       '--entry', name, '--inputs', '4'], capture_output=True)
                self.assertEqual(call.returncode, 2, call.stderr)
                d = json.loads(call.stderr)['diagnostic']
                self.assertEqual((d['code'], Path(d['source']).name, d['line']), ('S_ENTRY', source.name, 2))

    def test_package_values_roundtrip_without_sources(self):
        with tempfile.TemporaryDirectory() as cwd:
            root = Path(cwd)
            source = root / 'packets.vive'
            source.write_bytes((ROOT / 'surface/tests/records/outcomes/public/packets.vive').read_bytes())
            (root / 'vive.toml').write_text('[package]\nlanguage="1"\nname="values"\nversion="1"\n'
                                           '[[module]]\nname="packets"\nsurface=["packets.vive"]\n')
            command = [ROOT / 'vive']
            archive = root / 'packets.vpkg'
            subprocess.check_output([*command, 'package', 'pack', root, '--body', '*', '-o', archive])
            lines = source.read_text().splitlines()
            source.unlink()
            missing = subprocess.run([*command, 'surface', 'run', archive, '--entry',
                                      'packets.unknown'], capture_output=True)
            self.assertEqual(missing.returncode, 2, missing.stderr)
            self.assertEqual(json.loads(missing.stderr)['diagnostic']['code'], 'S_ENTRY')
            raw = subprocess.check_output([*command, 'run', archive, '--entry', 'packets.make_result',
                                           '--inputs', '7', '1'])
            self.assertEqual(json.loads(raw), dict(status='ok', result=[0, 7, 1]))
            value = {'tag': 'Ok', 'payload': [{'left': 7, 'ready': True}]}
            out = subprocess.check_output([*command, 'surface', 'run', archive, '--entry',
                                           'packets.copy_result', '--inputs', json.dumps(value)])
            self.assertEqual(json.loads(out), dict(status='ok', value=value))
            bad = subprocess.run([*command, 'surface', 'run', archive, '--entry',
                                  'packets.copy_result', '--inputs', '{"tag":"Missing","payload":[]}'],
                                 capture_output=True)
            self.assertEqual(bad.returncode, 2)
            d = json.loads(bad.stderr)['diagnostic']
            self.assertEqual(d['code'], 'S_INPUT')
            self.assertIn('Ok, Err', d['message'])
            self.assertTrue(lines[d['line'] - 1][d['column'] - 1:].startswith('copy_result'))

    def test_compiler_failure_preserves_the_destination(self):
        with tempfile.TemporaryDirectory() as cwd:
            target = Path(cwd) / 'program'
            target.write_bytes(b'previous build')
            result = subprocess.run(
                [ROOT / 'vive', 'build', SUM, '--entry', 'sum_to', '--inputs', '10', '-o', target],
                env=dict(os.environ, CC=str(Path(cwd) / 'missing')), capture_output=True)
            self.assertEqual(result.returncode, 3, result.stderr)
            self.assertEqual(target.read_bytes(), b'previous build')
            self.assertEqual(list(Path(cwd).iterdir()), [target])
