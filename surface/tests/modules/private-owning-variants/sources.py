"""Literal module adaptation of the retained writer policy; no compiler oracle."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
BASE = ROOT / 'surface/authoring/consuming-variants/fused-source.vive'

CLIENT = '''module client;
import worker as w;
pub run(a:w.Byte,b:w.Byte,should_resolve:Bool,guard:w.Guard)->w.Score {
  return w.run(a,b,should_resolve,guard);
}
'''

OUTSIDE = '''module outside;
pub domain Done=0..0;
pub domain Code=0..63;
pub resource Other using close;
close(take owner:Other)->Result[Done,Code] = close_clean;
'''


def worker_source():
    source = BASE.read_text()
    original = 'module writer_uncertainty_fused_control;'
    if source.count(original) != 1:
        raise ValueError('one retained writer module declaration required')
    source = source.replace(original, 'module worker;', 1)
    for name in ('Byte', 'Guard', 'Score'):
        original = f'domain {name} ='
        if source.count(original) != 1:
            raise ValueError('one exact boundary-domain declaration required')
        source = source.replace(original, 'pub '+original, 1)
    return source


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError('one literal mutation site required: '+repr(before))
    return source.replace(before, after, 1)


def materialize(root, *, worker=None, client=CLIENT, extra=None):
    (root/'worker.vive').write_text(worker_source() if worker is None else worker)
    (root/'client.vive').write_text(client)
    for name, source in (extra or {}).items():
        (root/name).write_text(source)
    return root/'client.vive'
