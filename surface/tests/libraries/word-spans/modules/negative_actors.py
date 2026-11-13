"""Root-authored Source actors for the independently frozen refusal policy.

Construct text only; neither compiler output nor diagnostics choose expectations.
"""
import json
from pathlib import Path


def actors():
    here = Path(__file__).resolve().parent
    base = {name: (here / name).read_text() for name in ['source.vive', 'word_library.vive']}
    policy = {row['id'].split('-', 1)[0]: row['proposed_code']
              for row in json.loads((here / 'REFUSALS.json').read_text())['source']}
    rows = []

    def add(label, changes, *, extra=None):
        files = dict(base)
        for name, old, new in changes:
            if old not in files[name]:
                raise ValueError('actor source anchor missing: ' + label)
            files[name] = files[name].replace(old, new, 1)
        files.update(extra or {})
        code = label.split('-', 1)[0]
        rows.append(dict(id=label, policy_id=code, files=files, entry='read_window',
                         provider=True, expected_code=policy[code]))

    client, library = 'source.vive', 'word_library.vive'
    imported = 'import word_library as lib;'
    add('F01-third-module', [(client, imported, imported + '\nimport extra as extra;')],
        extra={'extra.vive': 'module extra;pub domain N=0..1;\n'})
    add('F02-second-alias', [(client, imported, imported + '\nimport word_library as other;')])
    public = ['length', 'read_helper', 'nested_helper', 'choose', 'guarded', 'indexed', 'read_provider']
    add('F03-private-library', [(library, 'pub ' + name + '(', name + '(') for name in public])
    start = base[library].index('pub length(')
    end = base[library].index('pub read_helper(')
    add('F04-public-prototype', [(library, base[library][start:end],
                                 'pub length(view words:Words)->Index;\n')])
    add('F05-private-helper', [(client, 'lib.read_helper(input[first..last],index)',
                              'lib.read_private(input[first..last],index)')])
    add('F06-private-domain', [(client, 'index:lib.Index', 'index:lib.Small')])
    add('F07-wrong-alias', [(client, 'lib.length(input[first..last])',
                           'missing.length(input[first..last])')])
    for label, suffix in [
        ('F08-projection', '\ncore {missing}->Bool;\n'),
        ('F09-unused-Bytes', '\nunused(view bytes:Bytes)->Bool{return true;}\n'),
        ('F10-unused-host', '\nunused(view row:host Row)->Bool{return true;}\n'),
        ('F11-unused-resource', '\nresource Handle;\n'),
        ('F12-multiple-roots', '\nunused(view a:Words,view b:Words)->Bool{return true;}\n'),
        ('F14-count-loop', '\nunused()->Bool{for i in 0..1 {} return true;}\n'),
    ]:
        add(label, [(library, base[library], base[library] + suffix)])
    add('F12-missing-view', [(library, 'pub read_helper(view words:Words',
                            'pub read_helper(words:Words')])
    add('F13-shorthand-forwarding', [(client, base[client],
                                     base[client] + '\npub forwarded = lib.read_helper();\n')])
    add('F15-local-domain', [
        (client, imported, imported + '\npub domain LocalIndex=0..4294967295;'),
        (client, 'index:lib.Index', 'index:LocalIndex'),
    ])
    add('F16-stored-window', [(client, 'return lib.read_helper(input[first..last],index);',
                             'saved:=input[first..last];return lib.read_helper(input,index);')])
    return rows
