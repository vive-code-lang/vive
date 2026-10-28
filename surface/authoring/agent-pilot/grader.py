"""Fixed public scalar oracle through real admission, Reference and native code."""
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(ROOT / 'surface/tests'))
from oracles import expected, inputs
from propagation.transport import caller


def command(argv, cwd, timeout=120, env=None):
    """Kill the whole child group on timeout; never leave generated code running."""
    started = time.monotonic()
    with subprocess.Popen(list(map(str, argv)), cwd=cwd, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, start_new_session=True) as process:
        try:
            stdout, stderr = process.communicate(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            stdout, stderr = process.communicate()
            timed_out = True
        return dict(argv=list(map(str, argv)), exit_code=process.returncode,
                    stdout=stdout, stderr=stderr, timed_out=timed_out,
                    seconds=time.monotonic()-started)


def source_text(response):
    """Only remove one enclosing Markdown fence. Never repair generated code."""
    stripped = response.strip()
    match = re.fullmatch(r'```[^\n`]*\n([\s\S]*?)\n```', stripped)
    if match:
        return match[1] + '\n', 'enclosing-fence-removed'
    return response, 'none'


def shape(task, language, source):
    """Coarse algorithm screening, not an algorithm-equivalence proof.

    Comments cannot satisfy the checks. Successful sources also remain in the
    public record for inspection. Behavioral truth comes from the other stages.
    """
    text = re.sub(r'/\*[\s\S]*?\*/|//[^\n]*|#[^\n]*', '', source)
    if task == 'triangle':
        if language == 'surface':
            return bool(re.search(r'\bwhile\b', text) and re.search(r'\+\s*1\b', text))
        return bool(re.search(r'(?m)^\s*\w+:', text) and
                    re.search(r'\bjump\s+\w+', text) and
                    re.search(r'\badd\s+\w+\s+\w+\s+1\b', text))
    if task == 'compose':
        if language == 'surface':
            # Calls occur in solve; declarations alone cannot count as calls.
            body = re.split(r'\bpub\s+solve\b', text, maxsplit=1)[-1]
            body = body.partition('{')[2]
            calls = re.findall(r'\b(\w+)\s*\(', body)
            helpers = set(re.findall(r'(?m)^\s*(\w+)\s*\([^)]*\)\s*->', text)) - {'solve'}
        else:
            body = re.search(r'\bproc\s+solve\b([\s\S]*?)\bend\b', text)
            calls = re.findall(r'\bcall\s+(\w+)\b', body[1] if body else '')
            helpers = set(re.findall(r'\bproc\s+(\w+)\b', text)) - {'solve'}
        return any(calls.count(name) >= 2 for name in helpers)
    return True


def grade(task, language, source, out, lake):
    out = Path(out); out.mkdir(parents=True, exist_ok=False)
    source_path = out / 'candidate.vive'; source_path.write_text(source)
    env = dict(os.environ, PATH=str(Path(lake).parent)+os.pathsep+os.environ['PATH'])
    report = dict(accepted=False, stage='source-shape', commands=[], observations={},
                  input_count=len(inputs(task['id'])))

    def run(label, argv, timeout=120):
        receipt = command(argv, CORE, timeout, env)
        (out / (label+'.stdout')).write_text(receipt['stdout'])
        (out / (label+'.stderr')).write_text(receipt['stderr'])
        report['commands'].append(dict(label=label, **receipt))
        if receipt['exit_code'] or receipt['timed_out']:
            report['feedback'] = f'{label}: ' + ('timeout' if receipt['timed_out'] else
                f"exit {receipt['exit_code']}\n{receipt['stdout']}\n{receipt['stderr']}")
            raise StopIteration
        return receipt['stdout']

    def verify(label, raw):
        observed = [json.loads(line) for line in raw.splitlines()]
        report['observations'][label] = observed
        cases = inputs(task['id'])
        if len(observed) != len(cases):
            report['feedback'] = f'{label}: expected {len(cases)} observations, got {len(observed)}'
            raise StopIteration
        for values, got in zip(cases, observed):
            want = expected(task['id'], values)
            wanted = dict(inputs=list(values), ok=want['status']=='ok',
                          words=[want['value']] if want['status']=='ok' else [], fault=None)
            if got != wanted:
                report['feedback'] = f'{label}: input {list(values)}: expected {wanted}, observed {got}'
                raise StopIteration

    try:
        if not shape(task['id'], language, source):
            report['feedback'] = ('Required algorithm shape absent: an increasing loop for triangle; '
                                  'two calls to the same declared helper inside solve for compose.')
            return report
        program, entry = source_path, 'solve'
        if language == 'surface':
            report['stage'] = 'surface-check-and-lower'
            program, entry = out/'lowered.vive', 'surface_export'
            run('surface-emit', [sys.executable, ROOT/'surface/vive', 'emit-core-export',
                source_path, '--entry', 'solve', '--output', program])
        report['stage'] = 'core-load-check-export'
        c = out/'candidate.c'
        c.write_text(run('core-export', [CORE/'.lake/build/bin/nativeC', 'export',
                                       program, entry, 'vive_outcome']))
        arity = task['arity']
        # Reject extra outputs/inputs before invoking a mismatched C ABI.
        header = re.search(r'bool vive_outcome\s*\(([^)]*)\)', c.read_text())
        if not header or len(header[1].split(',')) != arity + 1 or header[1].count('*') != 1:
            report['feedback'] = 'Export must have exactly the requested word inputs and one word output.'
            return report
        report['stage'] = 'reference'
        arguments = [','.join(map(str, value)) for value in inputs(task['id'])]
        verify('reference', run('reference', [lake, 'env', 'lean', '--run',
            ROOT/'surface/tests/results/Reference.lean', program, entry, *arguments]))
        host = out/'host.c'; host.write_text(caller(arity, 1))
        profiles = [('clang-O0', '/usr/sbin/clang', ['-O0']),
                    ('clang-O2', '/usr/sbin/clang', ['-O2']),
                    ('gcc-O2', '/usr/sbin/gcc', ['-O2']),
                    ('clang-san', '/usr/sbin/clang', ['-O1', '-g', '-fno-pie', '-no-pie',
                     '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]
        for label, cc, flags in profiles:
            report['stage'] = label
            binary = out/label
            run(label+'-compile', [cc, '-std=c11', *flags, '-I', CORE/'runtime', c, host, '-o', binary])
            verify(label, run(label, [binary, *arguments], timeout=20))
            if label.endswith('-san') and report['commands'][-1]['stderr']:
                report['feedback'] = 'Sanitizer execution emitted diagnostics: '+report['commands'][-1]['stderr']
                return report
        report.update(accepted=True, stage='accepted', feedback='All frozen input observations match.')
    except StopIteration:
        pass
    except Exception as error:
        report.update(stage='infrastructure-error', feedback=repr(error))
    finally:
        (out/'grade.json').write_text(json.dumps(report, indent=2)+'\n')
    return report
