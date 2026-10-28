"""Independent resource observations for complete model-authored clients."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
ACCOUNTING = ROOT / 'surface/tests/collections/opaque/accounting'
VECTOR = ACCOUNTING.parents[1] / 'vector'
PEER = ACCOUNTING.parent / 'peer/fixture'


def load_cases():
    spec = importlib.util.spec_from_file_location('resource_pilot_cases', ACCOUNTING / 'replay.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.corpus()


def source_text(response):
    match = re.fullmatch(r'```[^\n`]*\n([\s\S]*?)\n```', response.strip())
    return (match[1]+'\n', 'enclosing-fence-removed') if match else (response, 'none')


def shape(language, source):
    text = re.sub(r'/\*[\s\S]*?\*/|//[^\n]*|#[^\n]*', '', source)
    if language == 'surface':
        imports = re.findall(r'\bimport\s+(\w+)\s+as\s+(\w+)\s*;', text)
        if not imports or any(name != 'bag' for name, _ in imports): return False
        aliases = {alias for _, alias in imports}
        return any(all(re.search(r'\b'+alias+r'\.'+name+r'\s*\(', text)
                       for name in ('acquire', 'push', 'pop', 'release')) for alias in aliases)
    imports = re.findall(r'(?m)^\s*import\s+(\S+)\s*$', text)
    return (set(imports) == {'storage', 'library.vive'}
            and all(re.search(r'\bcall\s+vector_'+name+r'<word>(?:\s|$)', text)
                    for name in ('init', 'push', 'pop'))
            and (re.search(r'\bdrop\s+\w+', text) is not None
                 or re.search(r'\bcall\s+vector_drop<word>(?:\s|$)', text) is not None))


def grade(task, language, source, out, lake):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=False)
    source_path = out / 'candidate.vive'
    source_path.write_text(source)
    cases = load_cases()[task['id']]
    env = {**os.environ, 'PATH': str(Path(lake).absolute().parent)+os.pathsep+os.environ['PATH'],
           'LEAN_NUM_THREADS': '1'}
    report = dict(accepted=False, stage='source-shape', commands=[], observations={},
                  case_count=len(cases), manual_source_review='required after behavior acceptance')

    def run(label, argv, data=None, timeout=120):
        started = time.monotonic()
        with subprocess.Popen(list(map(str, argv)), cwd=CORE, env=env, text=True,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                start_new_session=True) as child:
            try:
                stdout, stderr = child.communicate(data, timeout=timeout)
                timed_out = False
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                stdout, stderr = child.communicate()
                timed_out = True
            code = child.returncode
        (out / (label+'.stdout')).write_text(stdout)
        (out / (label+'.stderr')).write_text(stderr)
        receipt = dict(label=label, argv=list(map(str, argv)), exit_code=code,
                       timed_out=timed_out, seconds=time.monotonic()-started,
                       stdout=stdout, stderr=stderr)
        report['commands'].append(receipt)
        if code or timed_out:
            report['feedback'] = label+': '+('timeout' if timed_out else f'exit {code}\n{stdout}\n{stderr}')
            raise StopIteration
        return stdout

    def verify(label, raw, reference=False):
        actual = [json.loads(line) for line in raw.splitlines()]
        report['observations'][label] = actual
        if len(actual) != len(cases):
            report['feedback'] = f'{label}: expected {len(cases)} observations, got {len(actual)}'
            raise StopIteration
        for case, observed in zip(cases, actual):
            expected = case['expected']
            if reference:
                expected = {k: expected[k] for k in ('status', 'words', 'allocation_attempts')}
                expected |= dict(elements_held=0, fault=None)
            if observed != expected:
                report['feedback'] = (f"{label}: input {case['inputs']}, denied allocation {case['deny_allocation']}: "
                                      f'expected {expected}, observed {observed}')
                raise StopIteration

    try:
        if not shape(language, source):
            report['feedback'] = 'Use the supplied library imports and actual acquire/init, push, pop and release/drop operations.'
            return report
        if language == 'surface':
            shutil.copyfile(ACCOUNTING / 'shared/bag.vive', out / 'bag.vive')
        else:
            for original, name in [('owned_vector.vive', 'library.vive'), ('compaction.vive', 'compaction.vive')]:
                shutil.copyfile(CORE / 'std' / original, out / name)
        for mode in (('inline', 'shared') if language == 'surface' else ('direct',)):
            folder = out / mode
            folder.mkdir()
            program = source_path
            if language == 'surface':
                report['stage'] = 'surface-check-and-lower'
                program = folder / 'lowered.vive'
                run(mode+'-emit', [ROOT / 'surface/vive', 'emit-core-export', source_path,
                    '--entry', task['surface_entry'], '--calls', mode,
                    '--core-library', CORE / 'std/owned_vector.vive', '--core-query', 'compiled',
                    '--lake', lake, '--output', program])
            report['stage'] = 'core-load-check-export'
            unit = run(mode+'-export', [CORE / '.lake/build/bin/nativeC', 'export',
                program, 'surface_export', 'vive_vector'])
            (folder / 'unit.c').write_text(unit)
            signature = re.search(r'bool vive_vector\s*\(([^)]*)\)', unit)
            if (not signature or len(signature[1].split(',')) != len(task['inputs'])+task['outputs']
                    or signature[1].count('*') != task['outputs']):
                report['feedback'] = 'Export must have exactly the requested word inputs and word output pointers.'
                return report
            fixture = VECTOR if task['id'] == 'application' else PEER
            operands = [','.join(map(str, c['inputs']))+'/'+str(c['deny_allocation']) for c in cases]
            report['stage'] = 'reference'
            verify(mode+'-reference', run(mode+'-reference', [lake, 'env', 'lean', '--run',
                fixture / 'Reference.lean', program, *operands]), reference=True)
            shutil.copyfile(fixture / 'observer.c', folder / 'observer.c')
            tape = ''.join(' '.join(map(str, c['inputs']+[c['deny_allocation']]))+'\n' for c in cases)
            profiles = dict(clang_O0=['/usr/sbin/clang', '-O0'], clang_O2=['/usr/sbin/clang', '-O2'],
                gcc_O2=['/usr/sbin/gcc', '-O2'], sanitized=['/usr/sbin/clang', '-O1', '-g',
                '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'])
            for name, flags in profiles.items():
                report['stage'] = name
                binary = folder / name
                run(mode+'-'+name+'-cc', [*flags, '-std=c11', '-I', CORE / 'runtime', folder / 'observer.c', '-o', binary])
                verify(mode+'-'+name, run(mode+'-'+name, [binary], data=tape, timeout=30))
                if name == 'sanitized' and report['commands'][-1]['stderr']:
                    report['feedback'] = 'Sanitizer diagnostics: '+report['commands'][-1]['stderr']
                    return report
        report.update(accepted=True, stage='accepted', feedback='All frozen value/allocation observations match.')
    except StopIteration:
        pass
    except Exception as error:
        report.update(stage='infrastructure-error', feedback=repr(error))
    finally:
        (out / 'grade.json').write_text(json.dumps(report, indent=2)+'\n')
    return report
