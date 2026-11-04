"""Deliberately wrong Core translations; original maps locate edits only."""
import re


def mutate(text, mapping, source, kind):
    if kind == 'wrap-u32-literals':
        changed, count = re.subn(r'\b4294967296\b', '0', text)
        assert count == 2
        return changed
    if kind == 'endpoint-as-count':
        changed, count = re.subn(r'^  sub (\w+) (\w+) \w+$', r'  set \1 \2', text, flags=re.M)
        assert count == 1
        return changed
    if kind in ('omit-window-extent', 'enter-provider-on-invalid-window'):
        pattern = r'(^  bytes\.len (\w+) \w+\n)  le \w+ \2 else [^\n]+\n'
        changed, count = re.subn(pattern, r'\1', text, flags=re.M)
        assert count == 1
        if kind == 'enter-provider-on-invalid-window':
            changed, count = re.subn(r'\b(v\d+)\[v\d+,v\d+\]', r'\1', changed)
            assert count == 1
        return changed
    if kind == 'erase-intermediate-guard':
        pattern = r'(^  add (\w+) \w+ \w+\n)  le \2 9 else [^\n]+\n'
        changed, count = re.subn(pattern, r'\1', text, flags=re.M)
        assert count == 1
        return changed
    assert kind == 'move-later-argument'
    lines = source.splitlines()
    number, body = next((n, line) for n, line in enumerate(lines, 1) if 'step(mode)' in line)
    column = body.index('step(mode)') + 1
    first = body.index('step(first)') + 1
    selected = [r['core_line'] for r in mapping['mappings']
                if r['line'] == number and column <= r['column'] < column + len('step(mode)')]
    insert = min(r['core_line'] for r in mapping['mappings']
                 if r['line'] == number and first <= r['column'] < first + len('step(first)')) - 1
    begin, end = min(selected) - 1, max(selected)
    assert insert < begin
    core = text.splitlines()
    moved = core[begin:end]
    assert sum('  call ' in line for line in moved) == 1
    del core[begin:end]
    core[insert:insert] = moved
    return '\n'.join(core) + '\n'
