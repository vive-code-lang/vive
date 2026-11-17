"""Frozen public-policy experiment. Fixtures only; no compiler or runtime calls."""
import importlib.util
from pathlib import Path

POLICY_HEAD = '''module writer_policy;
import writer_contract as w;
pub domain Guard = 0..1;
domain Tiny = 0..0;
'''
POLICY_BODY = '''  if !post { checked := Tiny(gate); }
  match report {
    Cleaned(clean) => {
      if post { checked := Tiny(gate); }
      return w.close_clean(clean);
    }
    DirtyLeft(dirty,cause) => {
      if post { checked := Tiny(gate); }
      return w.discard_dirty(dirty);
    }
    NoReceipt(unknown,cause) => {
      if post { checked := Tiny(gate); }
      return w.release_unknown(unknown);
    }
  }
}
'''


def policy_source(treatment):
    if treatment == 'candidate':
        opening = 'pub finish(take report:w.WriteState,gate:Guard,post:Bool)->Result[w.DoneValue,w.Code] {\n'
    elif treatment == 'control':
        opening = 'pub finish(take dirty:w.Dirty,gate:Guard,post:Bool)->Result[w.DoneValue,w.Code] {\n  report := w.flush_outcome(dirty);\n'
    else:
        raise ValueError('explicit control/candidate required')
    return POLICY_HEAD+'\n'+opening+POLICY_BODY


def client_source(treatment, client):
    if treatment not in ('control', 'candidate') or client not in ('a', 'b'):
        raise ValueError('explicit treatment and client required')
    result = 'Score(code)' if client == 'a' else '0'
    success = '0' if client == 'a' else '1'
    setup = '          report := w.flush_outcome(dirty);\n' if treatment == 'candidate' else ''
    owner = 'report' if treatment == 'candidate' else 'dirty'
    call = 'p.finish('+owner+',p.Guard(gate),post)'
    # B deliberately stores the already-copyable scalar Result before matching.
    if client == 'b':
        setup += '          settled := '+call+';\n'
        call = 'settled'
    return '''module client_'''+client+''';
import writer_contract as w;
import writer_policy as p;
pub domain Guard = 0..1;
pub domain Score = 0..'''+('63' if client == 'a' else '1')+''';

pub run(a:w.Byte,b:w.Byte,post:Bool,gate:Guard)->Score {
  match w.open_writer() {
    Err(code) => { return '''+result+'''; }
    Ok(clean) => {
      match w.queue(clean,a,b) {
        Err(empty,code) => { done := w.close_clean(empty); return '''+result+'''; }
        Ok(dirty) => {
'''+setup+'''          match '''+call+''' {
            Ok(_) => { return '''+success+'''; }
            Err(code) => { return '''+result+'''; }
          }
        }
      }
    }
  }
}
'''


def materialize(directory, *, repo, treatment, client):
    """Write one fresh three-module graph using unchanged maintained contract."""
    directory, repo = Path(directory), Path(repo)
    directory.mkdir(parents=True, exist_ok=False)
    path = repo/'surface/tests/modules/public-owning-contracts/sources.py'
    spec = importlib.util.spec_from_file_location('public_writer_contract_recipe', path)
    recipe = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(recipe)
    (directory/'writer_contract.vive').write_text(recipe.CONTRACT)
    (directory/'writer_policy.vive').write_text(policy_source(treatment))
    root = directory/('client_'+client+'.vive')
    root.write_text(client_source(treatment,client))
    return root
