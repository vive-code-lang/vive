"""Provider changes and independent observations for the scripted read protocol."""
from pathlib import Path
import re

LEXICAL = Path(__file__).resolve().parents[2]
CORE = LEXICAL.parents[4] / 'core'
PEER = CORE / 'bench/resource/read-continuations'


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def edit_procedure(text, name, change):
    start = text.index('proc ' + name + '(')
    end = text.index('\nend', start)
    return text[:start] + change(text[start:end]) + text[end:]


def provider_source(key):
    provider = (CORE / 'bench/resource/owned-read/protocol.vive').read_text()
    handlers = (PEER / 'fixture.vive.in').read_text()
    if key.startswith('reorder-'):
        handlers = edit_procedure(handlers, 'on_ready', lambda s: replace_once(s,
            'kind?:word, payload?:word, identity?:word, receipt?:word',
            'receipt?:word, identity?:word, payload?:word, kind?:word'))
    elif key.startswith('rename-'):
        handlers = edit_procedure(handlers, 'on_ready', lambda s: re.sub(r'\bidentity\b', 'generation', s))
    elif key == 'ambient-input':
        provider = edit_procedure(provider, 'late_ack', lambda s: replace_once(s,
            'done?:Settled@slot) ok slot done err slot late',
            'done?:Settled@slot, context:buffer<word>) ok slot done context err slot late context'))
        handlers = replace_once(handlers, 'call late_ack slot late ack done else fresh_ack',
                                'call late_ack slot late ack done data else fresh_ack')
    elif key.startswith('retained-'):
        def retain(s):
            s = replace_once(s, 'err slot\n', 'err slot data\n')
            return replace_once(s, '  drop data\n  return ok',
                '  drop kind\n  drop payload\n  drop identity\n  drop receipt\n  return err')
        handlers = edit_procedure(handlers, 'on_late', retain)
    elif key == 'write-before-target-validation':
        old = '  unpack source p data\n  call matches p n else wrong'
        provider = replace_once(provider, old, '  unpack source p data\n  set written value\n'
            '  buffer.exchange data 0 written else wrong\n  call matches p n else wrong')
    elif key == 'mislabel-retirement':
        handlers = replace_once(handlers, '  set kind 3', '  set kind 2')
    return provider + handlers


def source_text(key):
    """Reconstruct the archived source used by the pre-1.0 map receipts."""
    source = (LEXICAL / 'source/selector.vive').read_text()
    if key == 'rename-repaired':
        source = replace_once(source, 'return on_ready();', 'return on_ready(generation:identity);')
    elif key == 'swap-source-outputs':
        source = replace_once(source, 'return on_ready();', 'return on_ready(identity:payload,payload:identity);')
    elif key == 'retained-handled':
        source = replace_once(source, 'return on_late();',
            'on_late() { return ok(kind,payload,identity,receipt); } else { return on_retired(); }')
    return source


def expected_rows(base, key):
    """Only the independently frozen word permutations/recovery policy differ."""
    reference = [line.split('\t') for line in base['reference'].splitlines()]
    native = [line.split() for line in base['native'].splitlines()]
    changed = 0
    for ref, nat in zip(reference, native, strict=True):
        if ref[3] == '1': continue
        handler = ref[4].split()[0]
        if handler == 'on_ready' and key in ('reorder-stale', 'swap-source-outputs'):
            order = [3, 2, 1, 0] if key == 'reorder-stale' else [0, 2, 1, 3]
            words = ref[6].split(); ref[6] = ' '.join(words[i] for i in order)
            words = nat[1:5]; nat[1:5] = [words[i] for i in order]
            changed += 1
        elif handler == 'on_late' and key == 'retained-handled':
            assert ' data=buffer(0) ' in ref[4]
            ref[4] += '; on_retired slot=slice(0,0) data=buffer(0)'
            ref[6] = '3 0 0 0'; nat[1:5] = ['3', '0', '0', '0']; changed += 1
    assert (changed > 0) == (key in ('reorder-stale', 'swap-source-outputs', 'retained-handled'))
    return '\n'.join('\t'.join(r) for r in reference) + '\n', '\n'.join(' '.join(r) for r in native) + '\n'
