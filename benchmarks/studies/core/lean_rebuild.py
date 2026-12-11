"""Time implementation edits to the Lean compiler using a disposable Git snapshot."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time


TOOLS = ['vive', 'nativeC', 'packageCore', 'surfaceCompiler', 'declarations']
# Keep the edit the same when its declaration moves to a narrower module.
EDITS = {
    'call': (['Source/Call', 'Source/Instruction'], "expected '-> success", "require '-> success"),
    'ssa': (['Core/SSA/Build'], 'private def footprint', '@[noinline] private def footprint'),
    'protocol': (['ProtocolLibrary'], 'def primRule', '@[noinline] def primRule'),
    'expression': (['Surface/Frame/Expressions/Calls', 'Surface/Frame/Expressions'],
                   " declares '{formal}' at", " declared '{formal}' at"),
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


def measure(core, lake, cases):
    print(json.dumps(dict(case='initial', **build(core, lake))), flush=True)
    print(json.dumps(dict(case='unchanged', **build(core, lake))), flush=True)
    for name in cases:
        paths, old, new = EDITS[name]
        for relative in paths:
            source = core / 'Vive' / (relative + '.lean')
            if source.is_file() and old in source.read_text():
                break
        else:
            raise ValueError(f'{name}: no edit site matching {old!r}')
        source.write_text(source.read_text().replace(old, new, 1))
        result = build(core, lake, 'Vive.' + relative.replace('/', '.'))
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
