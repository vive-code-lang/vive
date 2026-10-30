"""Authored module composition around the independently qualified scope body."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLIC = ('Arm', 'Value', 'Total', 'Flow', 'Code')
ENTRY = '''module entry;
import worker as w;
import mirror as m;
pub run(a:w.Arm,b:w.Arm,x:w.Value,y:w.Value,flow:w.Flow)->Result[w.Total,w.Code] {
  return w.run(a,b,x,y,flow);
}
pub mirrored(a:m.Arm,b:m.Arm,x:m.Value,y:m.Value,flow:m.Flow)->Result[m.Total,m.Code] {
  return m.run(a,b,x,y,flow);
}
close_choice()->Bool { return true; }
decoy(value:w.Code)->w.Code { __vive_scope_0 := value; return __vive_scope_0; }
'''


def worker(policy='replace', name='worker'):
    assert policy in ('keep', 'replace')
    text = (HERE.parent/'client.vive.in').read_text().replace(
        'module failure_scope_candidate;', 'module '+name+';').replace('using replace', 'using '+policy)
    for domain in PUBLIC:
        text = text.replace('\ndomain '+domain+' ', '\npub domain '+domain+' ')
    return text + '\ndecoy(value:Code)->Code { __vive_scope_1 := value; return __vive_scope_1; }\n'


def write(directory, policy='replace'):
    root = Path(directory)
    (root/'worker.vive').write_text(worker(policy))
    (root/'mirror.vive').write_text(worker('keep' if policy=='replace' else 'replace', 'mirror'))
    entry = root/'entry.vive'; entry.write_text(ENTRY)
    return entry
