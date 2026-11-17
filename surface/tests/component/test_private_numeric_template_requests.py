"""Reserve numeric-template requests before recursively checking call actuals.

API admission only: emission expansion and runtime are separate boundaries.
"""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, load


API = {
    'module':'request_boundary', 'profile':'scalar-0',
    'domains':{'common.N':[0,9]},
    'functions':{'run':{'parameters':[['value','common.N']],'result':'common.N'}},
}


def materialize(directory, *, exceed=False):
    graph = Path(directory)
    (graph/'common.vive').write_text('module common;\npub domain N=0..9;\n')
    for worker in range(4):
        lines = [f'module worker{worker};', 'import common;',
                 'id[T](x:T)->T { return x; }',
                 'pub stage(value:common.N)->common.N {', '  out := value;']
        if exceed and worker==3:
            lines += ['  out = id(out);']*1023
            # After4095 previous requests, OUTER reserves request4096 before
            # its INNER actual requests4097. The inner token MUST refuse.
            lines += ['  out = id(id(out));']
        else:
            lines += ['  out = id(out);']*1024
        lines += ['  return out;', '}']
        (graph/f'worker{worker}.vive').write_text('\n'.join(lines)+'\n')
    root = graph/'root.vive'
    root.write_text("""module request_boundary;
import common;
import worker0 as w0;
import worker1 as w1;
import worker2 as w2;
import worker3 as w3;
pub run(value:common.N)->common.N {
  first := w0.stage(value);
  second := w1.stage(first);
  third := w2.stage(second);
  return w3.stage(third);
}
""")
    return root


class PrivateNumericTemplateRequests(unittest.TestCase):
    def test_4096_requests_across_four_templates_admit_api_without_emission(self):
        with tempfile.TemporaryDirectory() as directory:
            root = materialize(directory)
            self.assertEqual(len(list(Path(directory).glob('*.vive'))), 6)
            checked = load(root)
            wire = json.dumps(API,sort_keys=True,separators=(',',':')).encode()
            self.assertEqual(checked.api('run'),dict(API,fingerprint=hashlib.sha256(wire).hexdigest()))
            instances = [fn['template_instance'] for fn in checked.functions.values()
                         if 'template_instance' in fn]
            self.assertEqual(len(instances),4)
            self.assertEqual({row['declaration'] for row in instances},
                             {f'worker{i}.id' for i in range(4)})
            self.assertEqual({row['argument'] for row in instances},{'common.N'})
            self.assertEqual(sum(len(row['requests']) for row in instances),4096)
            for row in instances:
                worker = row['declaration'].split('.')[0]
                self.assertEqual(len(row['requests']),1024)
                self.assertEqual({r['function'] for r in row['requests']},{worker+'.stage'})
                self.assertEqual({r['source'] for r in row['requests']},{worker+'.vive'})

    def test_4097th_request_refuses_at_inner_actual_before_late_outer_completion(self):
        with tempfile.TemporaryDirectory() as directory:
            root = materialize(directory,exceed=True)
            lines = (Path(directory)/'worker3.vive').read_text().splitlines()
            # Literal authored site, independent of compiler output: line1029,
            # outer id at9 and inner id at12. The old late counter sees outer.
            self.assertEqual(lines[1028],'  out = id(id(out));')
            self.assertEqual(lines[1028].index('id(id')+1,9)
            with self.assertRaises(Diagnostic) as caught:
                load(root)
            error = caught.exception
            self.assertEqual(error.code,'S_LIMIT')
            self.assertEqual(error.message,'numeric template requests exceed 4096')
            self.assertEqual((error.token.source,error.token.line,error.token.column),
                             ('worker3.vive',1029,12))


if __name__ == '__main__':
    unittest.main()
