"""Time implementation edits to the Lean compiler using a disposable Git snapshot."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time


TOOLS = ['vive', 'nativeC', 'packageCore', 'surfaceCompiler', 'declarations']
# Match the same declaration across module moves and visibility changes.
EDITS = {
    'call': (['Source/Call', 'Source/Instruction'], "expected '-> success", "require '-> success"),
    'ssa': (['Core/SSA/Builder', 'Core/SSA/Build'], r'^(?:private )?def footprint\b', r'@[noinline] \g<0>'),
    'protocol': (['ProtocolLibrary'], 'def primRule', '@[noinline] def primRule'),
    'expression': (['Surface/Frame/Expressions/Calls', 'Surface/Frame/Expressions'],
                   r" declares '\{formal\}' at", " declared '{formal}' at"),
    'shared': (['Source/Instruction'], 'structure Invocation where', 'structure Invocation where\n  -- shared declaration'),
}


def build(core, lake, module=None):
    targets = []
    log = []
    ready = None
    start = time.perf_counter()
    with subprocess.Popen([lake, 'build', *TOOLS], cwd=core, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            log.append(line)
            match = re.search(r'\] Built (\S+)', line)
            if match:
                target = match[1]
                targets.append(target)
                if target == module:
                    ready = time.perf_counter() - start
        status = proc.wait()
    if status:
        raise RuntimeError(''.join(log))
    if module and ready is None:
        raise RuntimeError('Lake did not rebuild ' + module)
    return dict(module=module, module_seconds=ready, tools_seconds=time.perf_counter()-start,
                targets=len(targets), objects=sum(t.endswith(':c.o') for t in targets),
                linked=[t for t in TOOLS if t in targets])


def edit(core, name):
    paths, pattern, replacement = EDITS[name]
    for relative in paths:
        source = core / 'Vive' / (relative + '.lean')
        if not source.is_file():
            continue
        text, count = re.subn(pattern, replacement, source.read_text(), count=1, flags=re.MULTILINE)
        if count:
            source.write_text(text)
            return 'Vive.' + relative.replace('/', '.')
    raise ValueError(f'{name}: no edit site matching {pattern!r}')


def measure(core, lake, cases):
    print(json.dumps(dict(case='initial', **build(core, lake))), flush=True)
    print(json.dumps(dict(case='unchanged', **build(core, lake))), flush=True)
    for name in cases:
        result = build(core, lake, edit(core, name))
        print(json.dumps(dict(case=name, **result)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('revision')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cases', choices=EDITS, nargs='+', default=list(EDITS))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-lean-rebuild-') as tmp:
        archive = Path(tmp) / 'core.tar'
        subprocess.run(['git', 'archive', '-o', archive, args.revision, 'core'], check=True)
        subprocess.run(['tar', '-xf', archive], cwd=tmp, check=True)
        measure(Path(tmp) / 'core', args.lake, args.cases)


if __name__ == '__main__':
    main()
