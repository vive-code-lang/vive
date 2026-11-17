#!/usr/bin/env python3
"""Run a frozen resource cohort with durable requests, grades and usage."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

from grader import ACCOUNTING, CORE, HERE, ROOT, grade, source_text
from provider import audit

# The standalone runner is launched by path, outside the surface package.
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from surface.tools.core_interface import query
from surface.tools.core_declarations import select_declarations

PROTOCOL = 'resource-generation-v3'
INTERFACE_CONTEXT = 'checked-core-declarations-v1'
CORE_OPERATIONS = ('vector_init', 'vector_push', 'vector_pop', 'vector_drop')

SYSTEM = ('Implement the task using the supplied language and library contract. '
          'Return only the complete source file. You have no tools. '
          'Do not simulate tool calls or claim tests were run.')
BOUND_PATHS = ['core', 'surface/tools', 'surface/vive', 'surface/authoring/resource-pilot',
               'surface/tests/collections', 'surface/tests/propagation/transport.py']


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()


def usage_counts(provider):
    usage = provider.get('usage', {})
    fields = ('input_tokens', 'cache_creation_input_tokens', 'cache_read_input_tokens', 'output_tokens')
    if not all(type(usage.get(k)) is int and usage[k] >= 0 for k in fields):
        return dict(complete=False, raw=usage)
    return dict(complete=True, input=sum(usage[k] for k in fields[:3]),
                output=usage['output_tokens'], total=sum(usage[k] for k in fields), raw=usage)


def ask(cli, prompt, out):
    argv = [cli, '-p', '--model', 'claude-opus-5-5', '--effort', 'max',
            '--tools', '', '--strict-mcp-config', '--mcp-config', '{"mcpServers":{}}',
            '--setting-sources', '', '--settings', json.dumps({
                'switchModelsOnFlag': False, 'availableModels': ['claude-opus-5-5']}),
            '--safe-mode', '--no-session-persistence', '--output-format', 'json',
            '--system-prompt', SYSTEM, '--max-budget-usd', '2', '--no-chrome']
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='vive-resource-pilot-') as isolated:
        with subprocess.Popen(argv, cwd=isolated, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, text=True, start_new_session=True) as process:
            (out / 'request.json').write_text(json.dumps(dict(
                started_utc=datetime.now(timezone.utc).isoformat(), pid=process.pid,
                argv=argv, system=SYSTEM, prompt=prompt), indent=2)+'\n')
            try:
                stdout, stderr = process.communicate(prompt, timeout=900)
                timed_out = False
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                stdout, stderr = process.communicate()
                timed_out = True
            exit_code = process.returncode
    (out / 'provider.stdout').write_text(stdout)
    (out / 'provider.stderr').write_text(stderr)
    try:
        provider = json.loads(stdout)
        if not isinstance(provider, dict): raise ValueError('provider result is not an object')
    except (ValueError, TypeError):
        provider = {}
    result = dict(exit_code=exit_code, timed_out=timed_out, seconds=time.monotonic()-start,
                  provider=provider, usage=usage_counts(provider), stderr=stderr)
    (out / 'provider.json').write_text(json.dumps(result, indent=2)+'\n')
    return result


def interface(language, *, lake=None):
    if language == 'surface': return (ACCOUNTING / 'shared/bag.vive').read_text()
    checked = query(CORE / 'std/owned_vector.vive', lake=lake, engine='compiled')
    return json.dumps(select_declarations(checked, CORE_OPERATIONS), indent=2)+'\n'


def check_submission(result, task, language, source, out, lake):
    provider_audit = audit(result['provider'])
    if not provider_audit['comparable']:
        checked = dict(accepted=False, stage='provider-audit',
            feedback='Requested model identity or provider accounting did not match; cohort stopped.')
    elif (result['timed_out'] or result['exit_code'] or result['provider'].get('is_error')
          or result['provider'].get('stop_reason') != 'end_turn' or not source.strip()):
        checked = dict(accepted=False, stage='provider-error', feedback='No successful source submission returned.')
    else:
        checked = grade(task, language, source, out, lake)
    return provider_audit, checked


def prompt_for(task, language, attempts, *, lake=None):
    entry = task['surface_entry'] if language == 'surface' else 'surface_export'
    context = ('exact Surface source' if language == 'surface' else
               'checked Core declaration metadata; not source syntax')
    prompt = ((HERE / (language+'.md')).read_text()+'\n\n'+(HERE / 'operations.md').read_text()
              +'\n\nSupplied library interface ('+context+'):\n'+interface(language, lake=lake)
              +'\nTask: '+task['id']+'\n'+task['contract']
              +'\nEntry: '+entry+'. Input order: '+', '.join(task['inputs'])
              +'. Return only the complete client source.\n')
    for index, attempt in enumerate(attempts, 1):
        prompt += (f'\nPrevious submission {index}:\n'+attempt['response']
                   +f'\nChecker feedback {index}:\n'+attempt['model_feedback']+'\n')
    return prompt


def summary(report):
    result = {}
    for language in ('surface', 'core'):
        tasks = [t for t in report['tasks'] if t['language'] == language]
        attempts = [a for t in tasks for a in t['attempts']]
        complete = bool(attempts) and all(a.get('usage', {}).get('complete', False) for a in attempts)
        known = sum(a['usage']['total'] for a in attempts if a.get('usage', {}).get('complete'))
        accepted = sum(t.get('accepted', False) for t in tasks)
        result[language] = dict(tasks_started=len(tasks), accepted=accepted, requests=len(attempts),
            first_pass=sum(bool(t['attempts']) and t['attempts'][0].get('grade', {}).get('accepted', False) for t in tasks),
            usage_complete=complete, known_provider_tokens=known,
            tokens_per_accepted_task=known/accepted if complete and accepted else None,
            visible_exchange_tokens={name: sum(a.get('visible_tokens', {}).get(name, 0) for a in attempts)
                                     for name in ('cl100k_base', 'o200k_base')})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--qualification', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--claude', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--resume', action='store_true')
    args = parser.parse_args()
    import tiktoken
    assert tiktoken.__version__ == '0.12.0'
    encoders = {name: tiktoken.get_encoding(name) for name in ('cl100k_base', 'o200k_base')}
    qualified = json.loads(args.qualification.read_text())
    assert qualified['status'] == 'passed'
    assert qualified['core_tools_built_from'] == args.core_tools_built_from
    assert len(qualified['accepted']) == 6 and len(qualified['mutants']) == 8
    assert all(c['grade']['accepted'] for c in qualified['accepted'])
    assert all(not c['grade']['accepted'] and c['grade']['stage'] == 'reference' for c in qualified['mutants'])
    assert len(qualified.get('release_controls', [])) == 1, 'Qualify wrapper-only release before a new cohort'
    assert qualified['release_controls'][0]['grade']['accepted']
    assert not git('status', '--porcelain'), 'Freeze the entire tracked checkout before model requests'
    subprocess.run(['git', 'diff', '--exit-code', args.core_tools_built_from, '--', 'core'], cwd=ROOT, check=True)
    subprocess.run(['git', 'diff', '--exit-code', qualified['source_start'], '--',
        'core', 'surface/tools', 'surface/vive', str(HERE / 'grader.py'), str(HERE / 'tasks.json'),
        'surface/tests/collections'], cwd=ROOT, check=True)
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=args.resume)
    path = out / 'cohort.json'
    if args.resume:
        report = json.loads(path.read_text())
        assert (report.get('protocol'), report.get('interface_context')) == (PROTOCOL, INTERFACE_CONTEXT), (
            'Checked metadata context requires a separate v3 cohort; do not resume a historical cohort')
        assert report['core_tools_built_from'] == args.core_tools_built_from
        subprocess.run(['git', 'diff', '--exit-code', report['source'], '--', *BOUND_PATHS], cwd=ROOT, check=True)
        report.setdefault('resume_revisions', []).append(git('rev-parse', 'HEAD'))
    else:
        report = dict(status='running', source=git('rev-parse', 'HEAD'),
            protocol=PROTOCOL, protocol_document='surface/authoring/resource-pilot/PROTOCOL-v3.md',
            interface_context=INTERFACE_CONTEXT,
            qualification_source=qualified['source_start'],
            core_tools_built_from=args.core_tools_built_from,
            model='claude-opus-5-5', effort='max', tasks=[],
            cli_version=subprocess.check_output([args.claude, '--version'], text=True).strip(),
            tokenizers=list(encoders), tokenizer_version=tiktoken.__version__,
            max_requests_per_task=3, timeout_seconds=900, cli_request_budget_usd=2,
            limits='Public, fixed-context resource development cohort. No held-out, adaptive retrieval or aggregate gate claim.')
    def save():
        report['summary'] = summary(report)
        temp = path.with_suffix('.tmp')
        temp.write_text(json.dumps(report, indent=2)+'\n')
        temp.replace(path)
    save()
    try:
        tasks = json.loads((HERE / 'tasks.json').read_text())['tasks']
        for index, task in enumerate(tasks):
            for language in (('surface', 'core') if index % 2 == 0 else ('core', 'surface')):
                item = next((t for t in report['tasks'] if t['id'] == task['id'] and t['language'] == language), None)
                if item is None:
                    item = dict(id=task['id'], language=language, attempts=[], accepted=False)
                    report['tasks'].append(item)
                    save()
                if item.get('finished'): continue
                if any('grade' not in a or 'model_feedback' not in a for a in item['attempts']):
                    raise RuntimeError('Interrupted attempt must be audited before continuation')
                if any(not audit(a['provider'])['comparable'] or a['grade']['stage'] == 'provider-error'
                       for a in item['attempts']):
                    raise RuntimeError('Provider failure closes this cohort; retain it and freeze a separate run')
                for number in range(len(item['attempts'])+1, 4):
                    # Stop before a request if an external process changed a bound source.
                    subprocess.run(['git', 'diff', '--exit-code', report['source'], '--', *BOUND_PATHS], cwd=ROOT, check=True)
                    request = out / (task['id']+'-'+language+'-'+str(number))
                    if request.exists(): raise RuntimeError('Orphan request may have consumed tokens; inspect before resuming')
                    request.mkdir()
                    prompt = prompt_for(task, language, item['attempts'], lake=args.lake)
                    print(task['id'], language, 'request', number, flush=True)
                    result = ask(args.claude, prompt, request)
                    response = result['provider'].get('result', '')
                    if not isinstance(response, str): response = ''
                    source, normalization = source_text(response)
                    attempt = dict(number=number, system=SYSTEM, prompt=prompt, response=response,
                        source=source, normalization=normalization, **result,
                        visible_tokens={name: sum(len(enc.encode(text, disallowed_special=()))
                            for text in (SYSTEM, prompt, response)) for name, enc in encoders.items()})
                    item['attempts'].append(attempt)
                    save()
                    # Retain the paid response before refusing a changed grader/compiler.
                    subprocess.run(['git', 'diff', '--exit-code', report['source'], '--', *BOUND_PATHS], cwd=ROOT, check=True)
                    attempt['provider_audit'], checked = check_submission(
                        result, task, language, source, request / 'grade', args.lake)
                    feedback = checked['feedback'].replace(str(request), '$REQUEST').replace(str(ROOT), '$VIVE_ROOT')
                    attempt.update(grade=checked, model_feedback=feedback[:3000]+(
                        '\n[feedback truncated at 3000 characters]' if len(feedback) > 3000 else ''),
                        feedback_truncated=len(feedback) > 3000)
                    if checked['accepted']:
                        item.update(accepted=True, finished=True,
                            final_source_tokens={name: len(enc.encode(source, disallowed_special=())) for name, enc in encoders.items()})
                    save()
                    print(' ', checked['stage'], 'provider tokens', attempt['usage'].get('total', 'unknown'), flush=True)
                    if checked['stage'] in ('infrastructure-error', 'provider-audit', 'provider-error'):
                        raise RuntimeError(checked['stage']+' retained; inspect before continuation')
                    if item['accepted']: break
                item['finished'] = True
                save()
        report['status'] = 'complete'
        save()
    except BaseException as error:
        report.update(status='interrupted', error=repr(error))
        save()
        raise


if __name__ == '__main__':
    main()
