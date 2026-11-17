"""Private exact stored-envelope return fixtures; no compiler/runtime calls."""
from pathlib import Path

BASE = 'surface/tests/libraries/variant-results/owners.vive'
DOMAINS = '''domain Guard = 0..1;
domain Tiny = 0..0;
domain Done = 0..0;
'''
CONTROL = '''check_gate(gate:Guard)->Done {
  checked:Tiny := Tiny(gate);
  return 0;
}
'''
CANDIDATE = '''relay_delivery(take held:Delivery,gate:Guard)->Delivery {
  checked:Tiny := Tiny(gate);
  return held;
}
'''
MATCH = '''  match HELD {
    Empty => { changed:Value := number + 1; return Ok(changed); }
    Granted(ticket) => { return settle(ticket); }
    Denied(reason) => { return Ok(reason); }
  }
}
'''


def source(repo, treatment):
    original = (Path(repo)/BASE).read_text()
    boundary = '\npub receive('
    if original.count(boundary) != 1:
        raise ValueError('one retained receive boundary required')
    if treatment == 'control':
        helper, setup, held = CONTROL, '  checked := check_gate(helper_gate);\n', 'held'
    elif treatment == 'candidate':
        helper, setup, held = CANDIDATE, '  returned := relay_delivery(held,helper_gate);\n', 'returned'
    else:
        raise ValueError('explicit treatment required')
    return original.split(boundary,1)[0]+'\n\n'+DOMAINS+'\n'+helper+'''
pub receive(mode:Mode,number:Value,helper_gate:Guard,caller_gate:Guard)->Result[Value,Code] {
  held := issue(mode,number);
'''+setup+'''  caller_checked:Tiny := Tiny(caller_gate);
'''+MATCH.replace('HELD',held)
