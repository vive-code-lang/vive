"""Explicit public contract and a literal adaptation of the retained client policy."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[4]
BASE = ROOT/'surface/authoring/consuming-variants/fused-source.vive'

CONTRACT = '''module writer_contract;
pub domain Byte = 0..255;
pub domain Code = 0..63;
pub domain DoneValue = 0..0;
pub resource Clean using drop_clean;
pub resource Dirty using drop_dirty;
pub resource Uncertain using drop_uncertain;
pub sum Queued { Ok(Dirty), Err(Clean,Code) }
pub sum WriteState { Cleaned(Clean), DirtyLeft(Dirty,Code), NoReceipt(Uncertain,Code) }
pub sum Retry { Ok(Clean), Err(Dirty,Code) }
pub sum ResolvedState { Ok(Clean), Err(Uncertain,Code) }
drop_clean(take owner:Clean)->Result[DoneValue,Code] = close_clean;
drop_dirty(take owner:Dirty)->Result[DoneValue,Code] = discard_dirty;
drop_uncertain(take owner:Uncertain)->Result[DoneValue,Code] = release_unknown;
pub open_writer()->Result[Clean,Code] = open_writer;
pub queue(take owner:Clean,a:Byte,b:Byte)->Queued = queue;
pub flush_outcome(take owner:Dirty)->WriteState = flush_outcome;
pub retry_known(take owner:Dirty)->Retry = retry_known;
pub resolve(take owner:Uncertain)->ResolvedState = resolve;
pub close_clean(take owner:Clean)->Result[DoneValue,Code] = close_clean;
pub discard_dirty(take owner:Dirty)->Result[DoneValue,Code] = discard_dirty;
pub release_unknown(take owner:Uncertain)->Result[DoneValue,Code] = release_unknown;
'''

OUTSIDE = '''module outside;
pub domain Done=0..0;
pub domain Code=0..63;
pub resource Other using drop;
drop(take owner:Other)->Result[Done,Code] = other_discard;
'''

PUBLIC_OPERATIONS = ('open_writer', 'queue', 'flush_outcome', 'retry_known',
                     'resolve', 'close_clean', 'discard_dirty', 'release_unknown')
FINALIZERS = {'Clean': 'drop_clean', 'Dirty': 'drop_dirty', 'Uncertain': 'drop_uncertain'}


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError('one literal mutation site required: '+repr(before))
    return source.replace(before, after, 1)


def client_source():
    original = BASE.read_text()
    boundary = '\nscore('
    if original.count(boundary) != 1:
        raise ValueError('one retained policy boundary required')
    body = 'score('+original.split(boundary, 1)[1]
    names = ('Byte', 'Code', 'DoneValue', *PUBLIC_OPERATIONS)
    body = re.sub(r'\b('+ '|'.join(names)+r')\b', lambda m: 'w.'+m.group(), body)
    return '''module client;
import writer_contract as w;
pub domain Guard = 0..1;
domain Tiny = 0..0;
domain FinishMode = 0..2;
domain Tag = 0..14;
pub domain Score = 0..4194303;
'''+body


def materialize(root, *, contract=CONTRACT, client=None, extra=None):
    (root/'writer_contract.vive').write_text(contract)
    (root/'client.vive').write_text(client_source() if client is None else client)
    for name, source in (extra or {}).items():
        (root/name).write_text(source)
    return root/'client.vive'
