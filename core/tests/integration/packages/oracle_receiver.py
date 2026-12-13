"""Replay independent results through a shared typed interface and Core provider."""
import ctypes
import json
import shutil

from check import invoke, run
from mixed_oracle import ORACLE, module, observe


def receiver(tmp):
    p = tmp / 'receiver'
    p.mkdir()
    for name in ('api.vive', 'policy.vive', 'poke.vive'):
        shutil.copy(ORACLE / name, p / name)
    for name in ('p','q'):
        (p / f'{name}.vive').write_text('pub domain Small = 0..=2\n')
    cast = '''import p
import q
pub fn nominal_cast(x:p.Small):q.Small
  return q.Small(x)
'''
    (p / 'cast.vive').write_text(cast)
    cases = json.loads((ORACLE / 'CASES.json').read_text())['runtime_cases']
    def qualify(name):
        if name == 'ordinary':
            return 'probe.observe_ordinary'
        return ('casts.' if name == 'nominal_cast' else 'probe.') + name

    manifest = '[package]\nlanguage="1"\nname="receiver"\nversion="1"\n[dependencies]\nstd={modules=["result"]}\n'
    manifest += module('p','p.vive') + module('q','q.vive') + module('casts','cast.vive')
    manifest += module('probe','policy.vive','poke.vive',interface='api.vive') + '[exports]\n'
    for name in sorted({case['entry'] for case in cases}):
        manifest += f'"{qualify(name)}"="vive_{name}"\n'
    (p / 'vive.toml').write_text(manifest)
    cache, out = tmp / 'receiver-cache', p / 'oracle.so'
    invoke(p, cache, 'build', '-o', out)
    lib = ctypes.CDLL(str(out))
    for case in cases:
        name, expected = case['entry'], case['expected']
        observe(p, cache, getattr(lib, 'vive_'+name), qualify(name), case['semantic_inputs'],
                expected['words'] if expected['Core_ok'] else None, expected['pointer_words'])

    policy, client = p / 'policy.vive', p / 'cast.vive'
    body = policy.read_text()
    policy.write_text(body.replace('  return 2\n', '  return Small(x)\n'))
    invoke(p, cache, 'check', error="'code' is not definitely live")
    policy.write_text(body)
    client.write_text(cast.replace('q.Small(x)', 'x'))
    invoke(p, cache, 'check', error='expects q.Small')
    policy.write_text(body + '\nfn hidden(x:N):N => x\n')
    client.write_text('import probe\npub fn nominal_cast(x:probe.N):probe.N => probe.hidden(x)?\n')
    invoke(p, cache, 'check', error='probe.hidden')
    policy.write_text(body)
    client.write_text(cast)

    interface, provider = p / 'api.vive', p / 'poke.vive'
    declared, original = interface.read_text(), provider.read_text()
    for result, instruction, error in [('bool', 'bool-set v 2\n  return ok', 'expected bool literal'),
                                       ('bool', 'set v raw\n  return ok', 'expected word, found bool'),
                                       ('Small', 'int.set v 3\n  return ok', 'outside range'),
                                       ('Small', 'return err', 'live')]:
        interface.write_text(declared + f'\nfn narrow(raw:word) -> v:{result} ! e:Code\n')
        provider.write_text(original + f'\nimplements narrow in raw v? e?\n  {instruction}\nend\n')
        invoke(p, cache, 'check', error=error)
    print(f'{len(cases)} receiver cases passed on both targets, with nominal and split-exit rejections.')


if __name__ == "__main__":
    run(receiver)
