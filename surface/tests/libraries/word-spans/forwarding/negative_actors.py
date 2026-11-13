"""Root-authored text actors; diagnostic forecasts precede compiler execution."""
from pathlib import Path


def actors():
    here = Path(__file__).resolve().parent / 'alias'
    base = {name: (here / name).read_text() for name in ['source.vive', 'word_forward_library.vive']}
    rows = []

    def add(id, code, edits, extra=None):
        files = dict(base)
        for name, old, new in edits:
            if old not in files[name]:
                raise ValueError('missing frozen Source anchor: ' + id)
            files[name] = files[name].replace(old, new, 1)
        files.update(extra or {})
        rows.append(dict(id=id, policy_id=id.split('-', 1)[0], files=files,
                         entry='at_index', provider=True, expected_code=code))

    client, library = 'source.vive', 'word_forward_library.vive'
    alias = 'pub at_index = lib.read_helper();'
    add('R01-private-target', 'S_VISIBILITY', [(library, 'pub read_helper(', 'read_helper(')])
    add('R02-prototype-target', 'S_FORWARD', [(library,
        'pub read_helper(view words:Words,index:Index)->Read { return read_at(words,index); }',
        'pub read_helper(view words:Words,index:Index)->Read;')])
    add('R03-forwarding-chain', 'S_FORWARD', [
        (library, base[library], base[library] + '\npub chain = read_helper();\n'),
        (client, alias, 'pub at_index = lib.chain();'),
    ])
    add('R04-private-Core-provider', 'S_VISIBILITY', [(client, alias, 'pub at_index = lib.read_at();')])
    for value in ['0', 'false']:
        add('R05-bound-root-' + value, 'S_FORWARD', [(client, alias,
            'pub at_index = lib.read_helper(words:' + value + ');')])
    add('R06-Bool-for-index', 'S_TYPE', [(client, alias, 'pub at_index = lib.read_helper(index:true);')])
    add('R06-number-for-Bool', 'S_TYPE', [(client, 'pub yes = lib.flag(enabled:true);',
                                         'pub yes = lib.flag(enabled:1);')])
    add('R07-outside-domain', 'S_CONSTANT', [(client, alias, 'pub at_index = lib.read_helper(index:4294967296);')])
    add('R08-unknown-formal', 'S_FORWARD', [(client, alias, 'pub at_index = lib.read_helper(absent:1);')])
    add('R09-private-contract', 'S_VISIBILITY', [(library, 'pub domain Index=', 'domain Index=')])
    add('R09-local-substitution', 'S_TYPE', [(client, alias,
        'pub domain LocalIndex=0..4294967295;\npub at_index(view words:Words,index:LocalIndex)->lib.Read{return lib.read_helper(words,index);}')])
    add('R10-unused-window', 'S_VIEW', [(library, base[library], base[library] +
        '\nunused(view words:Words)->Bool{return flag(words[0..0],true);}\n')])
    imported = 'import word_forward_library as lib;'
    add('R11-third-module', 'S_VIEW', [(client, imported, imported + '\nimport extra as extra;')],
        {'extra.vive': 'module extra;pub domain N=0..1;\n'})
    add('R11-extra-alias', 'S_VIEW', [(client, imported, imported + '\nimport word_forward_library as other;')])
    for name, suffix in [
        ('Bytes', '\nunused(view data:Bytes)->Bool{return true;}\n'),
        ('host', '\nunused(view row:host Row)->Bool{return true;}\n'),
        ('resource', '\nresource Handle;\n'),
    ]:
        add('R12-unused-' + name, 'S_VIEW', [(library, base[library], base[library] + suffix)])
    add('R13-missing-view', 'S_VIEW', [(library, 'pub read_helper(view words:Words', 'pub read_helper(words:Words')])
    add('R13-two-roots', 'S_VIEW', [(library, 'pub read_helper(view words:Words,index:Index)',
                                  'pub read_helper(view words:Words,view other:Words,index:Index)')])
    add('R14-count-loop', 'S_VIEW', [(library, base[library], base[library] +
        '\nunused()->Bool{for i in 0..1 {} return true;}\n')])
    add('R15-stored-root', 'S_VIEW', [(library, '{ return read_at(words,index); }',
                                     '{ saved:=words;return read_at(words,index); }')])
    return rows
