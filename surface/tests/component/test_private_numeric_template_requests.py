"""Nested requests retain every call site and share the same instance."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import load


API = {
    'module':'request_boundary', 'profile':'scalar-0',
    'domains':{'common.N':[0,9]},
    'functions':{'run':{'parameters':[['value','common.N']],'result':'common.N'}},
}


def materialize(directory):
    graph = Path(directory)
    (graph/'common.vive').write_text('module common;\npub domain N=0..9;\n')
    for worker in range(4):
        lines = [f'module worker{worker};', 'import common;',
                 'id[T](x:T)->T { return x; }',
                 'pub stage(value:common.N)->common.N {', '  out := value;']
        if worker==3:
            lines += ['  out = id(out);']*1023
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
    def test_repeated_and_nested_requests_share_instances(self):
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
            self.assertEqual(sum(len(row['requests']) for row in instances),4097)
            for row in instances:
                worker = row['declaration'].split('.')[0]
                self.assertEqual(len(row['requests']),1025 if worker=='worker3' else 1024)
                self.assertEqual({r['function'] for r in row['requests']},{worker+'.stage'})
                self.assertEqual({r['source'] for r in row['requests']},{worker+'.vive'})

if __name__ == '__main__':
    unittest.main()
