"""Lexical observation duties and independently fallible, joined launches."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, export, request

ROOT = Path(__file__).resolve().parents[3]
CASES = ROOT / 'surface/tests/concurrency/scopes'
SOURCE = (CASES / 'source.vive').read_text()
HEADER = SOURCE.split('pub run(')[0]


class ScopedTasks(unittest.TestCase):
    def test_branches_and_repeated_scopes_reuse_only_joined_values(self):
        model = check(HEADER + """
sumDigits(n:Number)->Result[Number,Failure] {
    total:Number := 0;
    for i in 0..n {
        scope jobs {
            a := (spawn jobs { return digit(i); })?;
            b := (spawn jobs { return digit(1); })?;
            if i == 0 { total = await a; }
            else { total = total + (await a); }
            total = total + (await b);
            continue;
        }
    }
    scope jobs {
        a := (spawn jobs { return optional(total); })?;
        return await a;
    }
}
pub run(n:Number)->Number !{spawn} {
    match sumDigits(n) { Ok(x) => { return x; } Err(e) => { return 99; } }
}
""", source_profile='readonly-bytes')
        for n, expected in ((0, 99), (3, 6)):
            observed = request('run', **model.fields, entry='run', inputs=[n])['observation']
            self.assertEqual(observed, {'status': 'ok', 'value': expected})

    def test_observations_cannot_be_lost_duplicated_or_used_as_values(self):
        for old, new in (
            ('spawn digits', 'spawn other'),
            ('digit(c)', 'digit(units)'),
            ('(await hundreds)', 'hundreds'),
            ('(await units)', '(await hundreds)'),
            ('unused := await units;', ''),
            ('match await tens', 'if a == 0 { x := await units; } match await tens'),
            ('match await tens', 'while a == 0 { x := await units; } match await tens'),
            ('match await tens', 'x := (await tens)?; match optional(x)'),
            ('match await tens', 'test := a == 0 && (await units) == 0; match await tens'),
            ('Ok(n) => {', 'Ok(units) => { n := 1;'),
        ):
            with self.subTest(new=new), self.assertRaises(Diagnostic) as error:
                check(SOURCE.replace(old, new, 1))
            self.assertEqual(error.exception.code, 'S_SCOPE')

    def test_launches_join_even_after_later_refusal_or_trap(self):
        rows = [
            # Refuse the nth launch, then supply the four digits.
            ((0, 1, 2, 3, 4), 'LLLJJJ 1 0 4321'),
            ((0, 1, 0, 3, 4), 'LLLJJJ 1 1 0'),
            ((0, 1, 0, 3, 10), 'LLLJJJ 0 99 99'),
            ((1, 10, 2, 3, 4), 'X 1 1 0'),
            ((2, 1, 10, 3, 4), 'LXJ 1 1 0'),
            ((3, 1, 2, 10, 10), 'LLXJJ 1 1 0'),
            ((3, 1, 10, 3, 4), 'LLXJJ 0 99 99'),
            ((2, 10, 2, 3, 4), 'LXJ 0 99 99'),
        ]
        self.native(check(SOURCE), rows)

    def test_partitioned_children_keep_only_started_writes(self):
        source = (CASES / 'partition.vive').read_text()
        jobs = [line for line in source.splitlines() if '(spawn jobs' in line]
        reverse = source.replace('\n'.join(jobs), '\n'.join(reversed(jobs)))
        reverse = reverse.replace('end := Number(data.len);', 'end:Number := data.len;')
        for form, partial in ((source, '71220008'), (reverse, '70223338')):
            rows = [
                ((0, 1, 3), 'LLLJJJ 71223338 1 0 123'),
                ((3, 1, 3), f'LLXJJ {partial} 1 1 0'),
                ((1, 4, 3), '70000008 0 99 99'),
                ((0, 2, 2), 'LLLJJJ 71133338 1 0 204'),
            ]
            self.native(check(form, source_profile='readonly-bytes'), rows, '-DPARTITION')
        with self.assertRaises(Diagnostic) as error:
            check(source.replace('[low..high]', '[low..end]'), source_profile='readonly-bytes')
        self.assertEqual(error.exception.code, 'S_UNSUPPORTED')

    def test_mixed_template_instances_and_record_result_padding(self):
        source = """module mixed;
pub domain Number = 0..9999;
pub domain Digit = 0..9;
pub domain Failure = 0..0;
pub record Pair { lo:Number; hi:Digit; }
same[T](x:T)->T { return x; }
pub run(n:Number,d:Digit)->Result[Pair,Failure] !{spawn} {
    scope items {
        a := (spawn items { return same(n); })?;
        b := (spawn items { return same(d); })?;
        return Ok(Pair(await a, await b));
    }
}
"""
        self.native(check(source), [((0,), 'LLJJ 7 1 0 42'), ((2,), 'LXJ 0 1 1 0')], '-DPAIR')
        with self.assertRaises(Diagnostic) as error:
            check(source.replace('Pair(await a, await b)', 'Pair(await b, await a)'))
        self.assertEqual(error.exception.code, 'S_TYPE')

    def test_three_readers_share_an_incoming_view(self):
        body = """
read(view data:View,i:Number)->Number { return Number(data[i]); }
pub run(view data:View)->Result[Number,Failure] !{spawn} {
    scope jobs {
        a := (spawn jobs { return read(data,0); })?;
        b := (spawn jobs { return read(data,1); })?;
        c := (spawn jobs { return read(data,2); })?;
        return Ok((await a)*100 + (await b)*10 + (await c));
    }
}
"""
        for view, element in (('Bytes', 'uint8_t'), ('Words', 'uint64_t')):
            model = check(HEADER + body.replace('View', view), source_profile='readonly-bytes')
            self.native(model, [((0,), 'LLLJJJ 1 0 173'), ((3,), 'LLXJJ 1 1 0')],
                        '-DREADERS=' + element)

    def native(self, model, rows, *options):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary)
            program, host = path / 'workers.vive', path / 'host'
            for mode in ('inline', 'shared'):
                program.write_text(export(model, 'run', calls=mode)[0])
                code = subprocess.check_output([ROOT / 'core/.lake/build/bin/nativeC', 'export',
                                                program, 'surface_export', 'vive_run'])
                (path / 'workers.c').write_bytes(code)
                subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-pthread', *options,
                                '-I', ROOT / 'core/runtime', '-I', path, CASES / 'host.c',
                                '-o', host], check=True)
                for inputs, expected in rows:
                    with self.subTest(mode=mode, inputs=inputs):
                        got = subprocess.check_output([host, *map(str, inputs)], text=True)
                        self.assertEqual(got.strip(), expected)
