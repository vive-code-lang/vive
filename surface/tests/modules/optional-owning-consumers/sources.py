"""Prospective incoming optional-owner fixture; unchanged Delivery/provider."""
from pathlib import Path

BEFORE = '''  changed:Value := number + 1;
  match held {
    Empty => { return Ok(changed); }
    Granted(ticket) => { return settle(ticket); }
    Denied(reason) => { return Ok(reason); }
  }
}
'''
AFTER = '''  match held {
    Empty => { changed:Value := number + 1; return Ok(changed); }
    Granted(ticket) => { changed:Value := number + 1; return settle(ticket); }
    Denied(reason) => { changed:Value := number + 1; return Ok(reason); }
  }
}
'''


def source(repo, treatment, placement='before', *, bad_scalar=False):
    if treatment not in ('control', 'candidate') or placement not in ('before', 'after'):
        raise ValueError('explicit treatment and guard placement required')
    original = (Path(repo)/'surface/tests/libraries/variant-results/owners.vive').read_text()
    boundary = '\npub receive('
    if original.count(boundary) != 1:
        raise ValueError('one retained receive boundary required')
    header = original.split(boundary, 1)[0]
    if bad_scalar:
        if header.count('domain Value = 0..255;') != 1:
            raise ValueError('one exact Value declaration required')
        header = header.replace('domain Value = 0..255;', 'domain Value = 0..6;', 1)
    if treatment == 'control':
        helper = 'finish(mode:Mode,number:Value)->Result[Value,Code] {\n  held := issue(mode,number);\n'
        caller = '  return finish(mode,number);\n'
    else:
        helper = 'finish(take held:Delivery,number:Value)->Result[Value,Code] {\n'
        caller = '  held := issue(mode,number);\n  return finish(held,number);\n'
    return header+'\n\n'+helper+(BEFORE if placement == 'before' else AFTER)+'''\npub receive(mode:Mode,number:Value)->Result[Value,Code] {
'''+caller+'}\n'


def materialize(directory, *, repo, treatment, placement='before', bad_scalar=False):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=False)
    path = directory/'tickets.vive'
    path.write_text(source(repo,treatment,placement,bad_scalar=bad_scalar))
    return path
