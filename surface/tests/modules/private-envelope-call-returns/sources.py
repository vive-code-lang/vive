"""Additive private returned-call stages; no compiler/runtime invocation."""
import importlib.util
from pathlib import Path

LEAF = '''stage_leaf(take held:Delivery,leaf_gate:Guard)->Delivery {
  leaf_checked:Tiny := Tiny(leaf_gate);
  return held;
}
'''
MIDDLE = '''stage_middle(take held:Delivery,leaf_gate:Guard,wrapper_gate:Guard)->Delivery {
  wrapper_checked:Tiny := Tiny(wrapper_gate);
  RETURN
}
'''
OUTER = '''stage_outer(take held:Delivery,leaf_gate:Guard,wrapper_gate:Guard)->Delivery {
  RETURN
}
'''


def source(repo, treatment):
    repo = Path(repo)
    path = repo/'surface/tests/modules/private-envelope-returns/sources.py'
    spec = importlib.util.spec_from_file_location('prior_private_envelope_sources',path)
    prior = importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
    original = (repo/prior.BASE).read_text()
    boundary = '\npub receive('
    if original.count(boundary) != 1:
        raise ValueError('one retained receive boundary required')
    if treatment not in ('control','candidate'):
        raise ValueError('explicit treatment required')
    candidate = treatment == 'candidate'
    result = original.split(boundary,1)[0]+'\n\n'+prior.DOMAINS+'\n'+LEAF
    result += MIDDLE.replace('RETURN', 'return stage_leaf(held,leaf_gate);' if candidate else 'return held;')
    result += OUTER.replace('RETURN', 'return stage_middle(held,leaf_gate,wrapper_gate);' if candidate else 'return held;')
    for entry in ('receive_direct','receive_chain'):
        result += '\npub '+entry+'''(mode:Mode,number:Value,leaf_gate:Guard,wrapper_gate:Guard,caller_gate:Guard)->Result[Value,Code] {
  held := issue(mode,number);
'''
        if candidate:
            target = 'stage_middle' if entry == 'receive_direct' else 'stage_outer'
            result += '  returned := '+target+'(held,leaf_gate,wrapper_gate);\n'
        else:
            actual = 'held'
            if entry == 'receive_chain':
                result += '  outer := stage_outer(held,leaf_gate,wrapper_gate);\n'
                actual = 'outer'
            result += '  middle := stage_middle('+actual+',leaf_gate,wrapper_gate);\n'
            result += '  returned := stage_leaf(middle,leaf_gate);\n'
        result += '  caller_checked:Tiny := Tiny(caller_gate);\n'+prior.MATCH.replace('HELD','returned')
    return result


def depth_source(repo, wrappers):
    """Existing global height12 boundary; Source-only, not a runtime matrix."""
    if wrappers not in (10,11):
        raise ValueError('only the two frozen depth controls are materialized')
    text = source(repo,'candidate')
    old = '  returned := stage_outer(held,leaf_gate,wrapper_gate);'
    if text.count(old) != 1:
        raise ValueError('one chain entry anchor required')
    text = text.replace(old,'  returned := depth_'+str(wrappers-1)+'(held,leaf_gate);',1)
    for level in range(wrappers):
        target = 'stage_leaf' if level == 0 else 'depth_'+str(level-1)
        text += '\ndepth_'+str(level)+'(take held:Delivery,gate:Guard)->Delivery { return '+target+'(held,gate); }\n'
    return text
