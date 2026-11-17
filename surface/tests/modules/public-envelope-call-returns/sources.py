"""Prospective public-nominal returned Source calls; fixtures, not execution."""
import importlib.util
from pathlib import Path
ROOT = Path(__file__).resolve().parents[4]


def recipe(repo):
    path = Path(repo)/'surface/tests/modules/public-envelope-returns/sources.py'
    spec = importlib.util.spec_from_file_location('_formal_return_recipe', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def replace_once(text, before, after):
    if text.count(before) != 1:
        raise ValueError('one exact mutation site required: '+repr(before))
    return text.replace(before, after, 1)


FORWARD_HEAD = '''module writer_forward;
import writer_contract as w;
import writer_policy as p;
pub domain Guard = 0..1;
domain Tiny = 0..0;
'''
SELECTORS = '''
prefix_guard(post:Bool,gate:Guard)->f.Guard {
  if !post { return f.Guard(gate); }
  return f.Guard(0);
}
inner_guard(post:Bool,gate:Guard)->p.Guard {
  if post { if gate == 0 { return p.Guard(1); } }
  return p.Guard(0);
}
later_guard(post:Bool,gate:Guard)->p.Guard {
  if post { return p.Guard(Tiny(gate)); }
  return p.Guard(0);
}
'''


def helper_source(treatment, caller, target, *, chain=False):
    if treatment not in ('control','candidate') or caller not in ('private','public') or target not in ('local','imported'):
        raise ValueError('explicit treatment/caller/target required')
    before = 'Guard' if caller == 'public' else 'f.Guard'
    head = ('pub ' if caller == 'public' else '')+'forward(take held:w.WriteState,before:'+before+',inner:p.Guard)->w.WriteState {\n'
    body = '  checked:Tiny := Tiny(before);\n'
    if treatment == 'control':
        body += '  checked_inner:Tiny := Tiny(inner);\n  return held;\n}\n'
    else:
        body += '  return '+('leaf' if target=='local' else 'p.relay')+'(held,inner);\n}\n'
    if target == 'local':
        body += '\nleaf(take held:w.WriteState,inner:p.Guard)->w.WriteState {\n  checked:Tiny := Tiny(inner);\n'
        body += ('  return p.relay(held,p.Guard(0));\n}\n' if chain and treatment=='candidate' else '  return held;\n}\n')
    elif chain:
        raise ValueError('chain control is local leaf to imported public relay')
    return head+body


def materialize(directory, *, repo=ROOT, treatment, client, caller='public', target='imported', chain=False):
    directory = Path(directory)
    base = recipe(repo)
    root = base.materialize(directory, repo=repo, treatment='candidate', client=client)
    helpers = helper_source(treatment,caller,target,chain=chain)
    (directory/'writer_forward.vive').write_text(FORWARD_HEAD+(helpers if caller=='public' else ''))
    for which in ('a','b'):
        text = base.client_source('candidate',which,repo=repo)
        text = replace_once(text,'import writer_policy as p;','import writer_policy as p;\nimport writer_forward as f;')
        text = replace_once(text,'pub domain Guard = 0..1;','pub domain Guard = 0..1;\ndomain Tiny = 0..0;')
        call = ('f.forward' if caller=='public' else 'forward')+'(report,prefix_guard(post,gate),inner_guard(post,gate))'
        text = replace_once(text,'p.relay(report,p.Guard(gate))',call)
        text = replace_once(text,'p.finish(returned,p.Guard(0),post)','p.finish(returned,later_guard(post,gate),false)')
        text += SELECTORS+(helpers if caller=='private' else '')
        (directory/('client_'+which+'.vive')).write_text(text)
    return root


def materialize_neighbor(directory, *, repo=ROOT, row):
    root = materialize(directory,repo=repo,treatment='candidate',client='a',
                       caller=row.get('caller','public'),target=row.get('target','imported'))
    paths = {'forward':Path(directory)/'writer_forward.vive', 'policy':Path(directory)/'writer_policy.vive',
             'contract':Path(directory)/'writer_contract.vive','client':root}
    for prefix,path in paths.items():
        text = path.read_text()
        if prefix+'_replace' in row: text = replace_once(text,*row[prefix+'_replace'])
        path.write_text(text+row.get(prefix+'_append',''))
    return root
