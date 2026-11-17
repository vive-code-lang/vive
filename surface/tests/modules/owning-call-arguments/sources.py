"""Frozen nested stored-envelope argument recipes; no compiler/runtime calls."""
import importlib.util
from pathlib import Path
ROOT = Path(__file__).resolve().parents[4]


def recipe(repo, name):
    path = Path(repo)/('surface/tests/modules/'+name+'/sources.py')
    spec = importlib.util.spec_from_file_location('_argument_'+name.replace('-', '_'), path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError('one exact source anchor required: '+repr(before))
    return source.replace(before, after, 1)


STAGE_GUARD = '''
stage_guard(post:Bool)->p.Guard {
  if post { return p.Guard(1); }
  return p.Guard(0);
}
'''


def client_source(treatment, client, *, repo=ROOT, chain=False):
    if treatment not in ('control', 'candidate') or client not in ('a', 'b'):
        raise ValueError('explicit treatment/client required')
    old = recipe(repo, 'public-envelope-returns').client_source('candidate', client, repo=repo)
    old = replace_once(old, 'pub domain Guard = 0..1;', 'pub domain Guard = 0..1;\ndomain Tiny = 0..0;')
    stage = '          returned := p.relay(report,p.Guard(gate));\n'
    if treatment == 'control':
        setup = '          returned := p.relay(report,stage_guard(post));\n'
        if chain:
            setup += '          returned_twice := p.relay(returned,p.Guard(0));\n'
        owner = 'returned_twice' if chain else 'returned'
    else:
        setup = ''
        owner = 'p.relay(report,stage_guard(post))'
        if chain:
            owner = 'p.relay('+owner+',p.Guard(0))'
    old = replace_once(old, stage, setup)
    old = replace_once(old, 'p.finish(returned,p.Guard(0),post)',
        'p.finish('+owner+',p.Guard(Tiny(gate)),false)')
    return old+STAGE_GUARD


def materialize(directory, *, repo=ROOT, treatment, client, chain=False):
    directory = Path(directory)
    root = recipe(repo, 'public-envelope-returns').materialize(directory, repo=repo,
        treatment='candidate', client=client)
    for which in ('a', 'b'):
        (directory/('client_'+which+'.vive')).write_text(client_source(treatment, which, repo=repo, chain=chain))
    return root


def materialize_neighbor(directory, *, repo=ROOT, row):
    root = materialize(directory, repo=repo, treatment='candidate', client='a')
    for prefix, path in [('client', root), ('policy', Path(directory)/'writer_policy.vive'),
                         ('contract', Path(directory)/'writer_contract.vive')]:
        text = path.read_text()
        if prefix+'_replace' in row:
            text = replace_once(text, *row[prefix+'_replace'])
        path.write_text(text+row.get(prefix+'_append', ''))
    return root


TRACE_HEAD = '''module trace_client;
import writer_contract as w;
import writer_policy as p;
pub domain Guard = 0..1;
domain Tiny = 0..0;
domain Tag = 0..255;
pub domain Score = 0..63;
// Test-only scalar host effect; always OK(0) in the controlled native fixture.
stamp(tag:Tag)->Result[w.DoneValue,w.DoneValue] = arg_stamp;
mark(tag:Tag)->w.DoneValue {
  match stamp(tag) {
    Ok(value) => { return value; }
    Err(value) => { return value; }
  }
}
step(tag:Tag,gate:Guard)->p.Guard {
  seen := mark(tag);
  checked:Tiny := Tiny(gate);
  return p.Guard(0);
}
traced_relay(take held:w.WriteState,gate:Guard)->w.WriteState {
  seen := mark(20);
  checked:Tiny := Tiny(gate);
  return held;
}
ordered(left:p.Guard,take held:w.WriteState,right:p.Guard)->Result[w.DoneValue,w.Code] {
  entered := mark(40);
  return p.finish(held,p.Guard(0),false);
}
pub trace_run(left:Guard,inner:Guard,right:Guard)->Score {
  match w.open_writer() {
    Err(code) => { return Score(code); }
    Ok(clean) => {
      match w.queue(clean,17,33) {
        Err(empty,code) => { done := w.close_clean(empty); return Score(code); }
        Ok(dirty) => {
          report := w.flush_outcome(dirty);
'''
TRACE_TAIL = ''' {
            Ok(_) => { return 0; }
            Err(code) => { return Score(code); }
          }
        }
      }
    }
  }
}
'''


def trace_source(treatment):
    if treatment == 'control':
        setup = ('          left_value := step(10,left);\n'
                 '          returned := traced_relay(report,inner);\n'
                 '          right_value := step(30,right);\n')
        call = 'ordered(left_value,returned,right_value)'
    elif treatment == 'candidate':
        setup = ''
        call = 'ordered(step(10,left),traced_relay(report,inner),step(30,right))'
    else:
        raise ValueError('explicit treatment required')
    return TRACE_HEAD+setup+'          match '+call+TRACE_TAIL


def materialize_trace(directory, *, repo=ROOT, treatment):
    directory = Path(directory)
    recipe(repo, 'public-envelope-returns').materialize(directory, repo=repo,
        treatment='candidate', client='a')
    root = directory/'trace_client.vive'
    root.write_text(trace_source(treatment))
    return root
