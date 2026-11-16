"""Equally factored Source controls; admission, behavior and costs remain pending.

The public contract and retry policy are informed reuse from the maintained
packet. The only policy extension is the explicit retry/discard selector.
Nothing here generates or reconstructs the independently authored Core control.
"""
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/modules/public-owning-contracts/sources.py'


def packet():
    spec = importlib.util.spec_from_file_location('public_owning_contract_recipe', PACKET)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def policy_source(original):
    """Retain the original client helpers and every non-DirtyLeft policy path."""
    header = '            DirtyLeft(pending,first) => {\n'
    next_arm = '            NoReceipt(uncertain,first) => {'
    footer = '            }\n'
    if original.count(header) != 1 or original.count(next_arm) != 1:
        raise ValueError('one retained DirtyLeft policy arm required')
    start, stop = original.index(header), original.index(next_arm)
    branch = original[start:stop]
    if not branch.endswith(footer):
        raise ValueError('retained retry arm boundary changed')
    retry = branch[len(header):-len(footer)]
    # Reindent only. The old retry branch still returns on every selected arm;
    # when the Bool is false the same pending owner reaches explicit discard.
    retry = ''.join('  '+line if line.strip() else line
                    for line in retry.splitlines(keepends=True))
    replacement = header+'              if retry_pending {\n'+retry+'''              }
              match w.discard_dirty(pending) {
                Ok(_) => { return score(10,first,0,0); }
                Err(c) => { return score(11,first,c,0); }
              }
'''+footer
    source = original[:start]+replacement+original[stop:]
    before = 'pub run(a:w.Byte,b:w.Byte,should_resolve:Bool,guard:Guard) -> Score {'
    after = ('pub policy(a:w.Byte,b:w.Byte,should_resolve:Bool,guard:Guard,'
             'retry_pending:Bool) -> Score {')
    if source.count('module client;') != 1 or source.count(before) != 1:
        raise ValueError('retained module or closed scalar signature changed')
    return source.replace('module client;', 'module writer_policy;', 1).replace(before, after, 1)


def wrapper_source(name, selection):
    if name not in ('retry_client', 'discard_client') or selection not in ('true', 'false'):
        raise ValueError('literal policy wrapper required')
    return f'''module {name};
import writer_contract as w;
import writer_policy as p;
pub run(a:w.Byte,b:w.Byte,should_resolve:Bool,guard:p.Guard)->p.Score {{
  return p.policy(a,b,should_resolve,guard,{selection});
}}
'''


def files():
    retained = packet()
    return {
        'writer_contract.vive': retained.CONTRACT,
        'writer_policy.vive': policy_source(retained.client_source()),
        'retry_client.vive': wrapper_source('retry_client', 'true'),
        'discard_client.vive': wrapper_source('discard_client', 'false'),
    }


def materialize(root):
    root = Path(root)
    for name, source in files().items():
        (root/name).write_text(source)
    return {'retry': root/'retry_client.vive', 'discard': root/'discard_client.vive'}
