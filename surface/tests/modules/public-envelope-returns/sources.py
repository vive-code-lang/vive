"""Frozen #442 recipes only; no compiler, provider or runtime execution."""
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
VALIDATE = "\npub validate(gate:Guard)->w.DoneValue { checked:Tiny := Tiny(gate); return 0; }\n"
RELAY = "\npub relay(take report:w.WriteState,gate:Guard)->w.WriteState { checked:Tiny := Tiny(gate); return report; }\n"
LOCAL_RELAY = "\nlocal_relay(take report:w.WriteState)->w.WriteState { return report; }\n"


def _recipe(repo, name):
    path = Path(repo)/('surface/tests/modules/'+name+'/sources.py')
    spec = importlib.util.spec_from_file_location('_frozen_'+name.replace('-', '_'), path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError('one literal mutation site required: '+repr(before))
    return source.replace(before, after, 1)


def policy_source(treatment, *, repo=ROOT):
    if treatment not in ('control', 'candidate'):
        raise ValueError('explicit treatment required')
    # Existing finish body, guard order and selected cleanup are unchanged.
    return _recipe(repo, 'public-owning-consumers').policy_source('candidate') + (VALIDATE if treatment == 'control' else RELAY)


def client_source(treatment, client, *, repo=ROOT):
    if treatment not in ('control', 'candidate') or client not in ('a', 'b'):
        raise ValueError('explicit treatment and client required')
    source = _recipe(repo, 'public-owning-consumers').client_source('candidate', client)
    old = '          report := w.flush_outcome(dirty);\n'
    stage = ('          valid := p.validate(p.Guard(gate));\n' if treatment == 'control'
             else '          returned := p.relay(report,p.Guard(gate));\n')
    source = replace_once(source, old, old+stage)
    owner = 'report' if treatment == 'control' else 'returned'
    return replace_once(source, 'p.finish(report,p.Guard(gate),post)', 'p.finish('+owner+',p.Guard(0),post)')


def materialize(directory, *, repo=ROOT, treatment, client):
    """Fresh four-module graph; both client files are independent scalar roots."""
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=False)
    (directory/'writer_contract.vive').write_text(_recipe(repo, 'public-owning-contracts').CONTRACT)
    (directory/'writer_policy.vive').write_text(policy_source(treatment, repo=repo))
    for which in ('a', 'b'):
        (directory/('client_'+which+'.vive')).write_text(client_source(treatment, which, repo=repo))
    return directory/('client_'+client+'.vive')


def materialize_local(directory, *, repo=ROOT, import_private=False):
    """Isolate private-helper public-nominal return using the scalar control policy."""
    root = materialize(directory, repo=repo, treatment='control', client='a')
    source = root.read_text()+LOCAL_RELAY
    source = replace_once(source, '          valid := p.validate(p.Guard(gate));\n',
        '          valid := p.validate(p.Guard(gate));\n          returned_local := local_relay(report);\n')
    source = replace_once(source, 'p.finish(report,p.Guard(0),post)', 'p.finish(returned_local,p.Guard(0),post)')
    root.write_text(source)
    if import_private:
        root = Path(directory)/'client_b.vive'
        source = replace_once(root.read_text(), 'import writer_policy as p;', 'import writer_policy as p;\nimport client_a as a;')
        source = replace_once(source, '          valid := p.validate(p.Guard(gate));\n',
            '          valid := p.validate(p.Guard(gate));\n          stolen := a.local_relay(report);\n')
        root.write_text(replace_once(source, 'p.finish(report,p.Guard(0),post)', 'p.finish(stolen,p.Guard(0),post)'))
    return root


def materialize_neighbor(directory, *, repo=ROOT, row):
    root = materialize(directory, repo=repo, treatment='candidate', client='a')
    for prefix, path in [('policy', Path(directory)/'writer_policy.vive'),
                         ('contract', Path(directory)/'writer_contract.vive'), ('client', root)]:
        source = path.read_text()
        if prefix+'_replace' in row:
            source = replace_once(source, *row[prefix+'_replace'])
        source += row.get(prefix+'_append', '')
        path.write_text(source)
    return root
