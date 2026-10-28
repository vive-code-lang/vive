"""Run the frozen visible generation/repair pilot with resumable attempt records."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time

from grader import HERE, ROOT, grade, source_text

SYSTEM = ('You are implementing a small program in the supplied language. '
          'Use the supplied reference and task contract. Return only the complete source. '
          'You have no tools. Do not simulate tool calls or claim tests were run.')


def usage_counts(result):
    usage = result.get('usage', {})
    fields = ('input_tokens', 'cache_creation_input_tokens', 'cache_read_input_tokens', 'output_tokens')
    if not all(type(usage.get(k)) is int and usage[k] >= 0 for k in fields):
        return dict(complete=False, raw=usage)
    return dict(complete=True, input=sum(usage[k] for k in fields[:3]),
                output=usage['output_tokens'], total=sum(usage[k] for k in fields), raw=usage)


def feedback_text(feedback, workspace):
    text = feedback.replace(str(workspace), '$WORK').replace(str(ROOT), '$VIVE_ROOT')
    return (text[:3000] + ('\n[feedback truncated at 3000 characters]' if len(text)>3000 else ''), len(text)>3000)


def prompt(primer, task, attempts, seed=None):
    text = (primer + '\n\nTask: ' + task['id'] + '\n' + task['contract'] +
            '\nUse public solve / procedure solve, with the task input order and one result. '
            'Invalid inputs and checked arithmetic failure must refuse. '
            'Provide the smallest clear correct implementation using the primer.\n')
    if seed is not None:
        text += ('\nRepair this supplied initial program to meet that contract. '
                 'The checker has already found a defect. Return a complete corrected file.\n'
                 + seed['source'] + '\nInitial checker feedback:\n' + seed['model_feedback'] + '\n')
    for index, attempt in enumerate(attempts, 1):
        text += f'\nPrevious submission {index}:\n{attempt["response"]}\n'
        text += f'Checker feedback {index}:\n{attempt["model_feedback"]}\n'
    if attempts:
        text += '\nReturn a corrected complete file. Do not just describe a patch.\n'
    return text


def ask(cli, text, directory):
    argv = [cli, '-p', '--model', 'claude-opus-5-5', '--effort', 'max',
            '--tools', '', '--strict-mcp-config', '--mcp-config', '{"mcpServers":{}}',
            '--safe-mode', '--no-session-persistence', '--output-format', 'json',
            '--system-prompt', SYSTEM, '--max-budget-usd', '2', '--no-chrome']
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='vive-agent-pilot-') as isolated:
        with subprocess.Popen(argv, cwd=isolated, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True, start_new_session=True) as process:
            (directory/'request.json').write_text(json.dumps(dict(
                started_utc=datetime.now(timezone.utc).isoformat(), pid=process.pid,
                argv=argv, system=SYSTEM, prompt=text), indent=2)+'\n')
            try:
                stdout, stderr = process.communicate(text, timeout=900)
                timed_out = False
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                stdout, stderr = process.communicate()
                timed_out = True
            exit_code = process.returncode
    (directory/'provider.stdout').write_text(stdout)
    (directory/'provider.stderr').write_text(stderr)
    try:
        result = json.loads(stdout)
        if not isinstance(result, dict):
            raise ValueError('result is not an object')
    except (ValueError, TypeError):
        result = {}
    # The print JSON contains final text and usage, not an internal reasoning trace.
    record = dict(exit_code=exit_code, timed_out=timed_out, seconds=time.monotonic()-started,
                  provider=result, usage=usage_counts(result), stderr=stderr)
    (directory/'provider.json').write_text(json.dumps(record, indent=2)+'\n')
    return record


def summarize(report):
    summary = {}
    for language in ('surface', 'core'):
        tasks = [t for t in report['tasks'] if t['language']==language]
        attempts = [a for t in tasks for a in t['attempts']]
        complete = all(a.get('usage', {}).get('complete', False) for a in attempts)
        total = sum(a['usage']['total'] for a in attempts if a.get('usage', {}).get('complete'))
        accepted = sum(t.get('accepted', False) for t in tasks)
        summary[language] = dict(tasks_started=len(tasks), accepted=accepted,
            first_submission_success=sum(bool(t['attempts']) and t['attempts'][0].get('grade', {}).get('accepted',False) for t in tasks),
            requests=len(attempts), usage_complete=complete, known_provider_tokens=total,
            provider_tokens_per_accepted_task=total/accepted if accepted and complete else None,
            source_tokens={name:sum(t.get('final_source_tokens', {}).get(name,0) for t in tasks) for name in report['tokenizers']},
            visible_exchange_tokens={name:sum(a.get('visible_tokens',{}).get(name,0) for a in attempts) for name in report['tokenizers']})
    pairs = []
    for task in json.loads((HERE.parent/'tasks.json').read_text())['tasks']:
        found = {t['language']:t for t in report['tasks'] if t['id']==task['id']}
        if len(found)==2 and all(t.get('accepted') for t in found.values()):
            totals = {lang:sum(a['usage']['total'] for a in t['attempts'])
                      for lang,t in found.items() if all(a['usage']['complete'] for a in t['attempts'])}
            pairs.append(dict(id=task['id'], source_surface_core={name:found['surface']['final_source_tokens'][name]/
                found['core']['final_source_tokens'][name] for name in report['tokenizers']},
                provider_surface_core=totals['surface']/totals['core'] if len(totals)==2 else None))
    return dict(treatments=summary, successful_pairs=pairs,
                acceptance_gate='not evaluated: public scalar development cohort only')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--claude', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--qualification', type=Path, required=True)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--repairs', action='store_true', help='use the frozen six paired defective seeds')
    args = parser.parse_args()
    import tiktoken
    assert tiktoken.__version__ == '0.12.0'
    encoders = {name:tiktoken.get_encoding(name) for name in ('cl100k_base','o200k_base')}
    tasks = json.loads((HERE.parent/'tasks.json').read_text())['tasks']
    qualified = json.loads(args.qualification.read_text()); assert qualified['status']=='passed'
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=args.resume)
    path = out/'cohort.json'
    revision = subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip()
    dirty = subprocess.check_output(['git','status','--porcelain'], cwd=ROOT, text=True)
    assert not dirty, 'Freeze runner and primers before model requests'
    subprocess.run(['git','diff','--exit-code',args.core_tools_built_from,'--','core'],cwd=ROOT,check=True)
    if args.resume:
        report = json.loads(path.read_text())
        assert report.get('mode','generation')==('repairs' if args.repairs else 'generation')
        assert report['core_tools_built_from']==args.core_tools_built_from
        subprocess.run(['git','diff','--exit-code',report['source'],'--',
            'core','surface/compiler','surface/vive','surface/authoring/agent-pilot',
            'surface/authoring/tasks.json','surface/authoring/oracles.py',
            'surface/tests/results/Reference.lean','surface/tests/propagation/transport.py'],cwd=ROOT,check=True)
        report.setdefault('resume_revisions',[]).append(revision)
    else:
        report = dict(status='running', source=revision, core_tools_built_from=args.core_tools_built_from,
            protocol='110a74d3', qualification_source=qualified['source'],
            cli_version=subprocess.check_output([args.claude,'--version'],text=True).strip(),
            toolchains={cc:subprocess.check_output(['/usr/sbin/'+cc,'--version'],text=True).splitlines()[0] for cc in ('clang','gcc')},
            model='claude-opus-5-5', effort='max', tokenizers=list(encoders), tokenizer_version=tiktoken.__version__,
            max_requests_per_task=3, max_seconds_per_request=900, cli_budget_usd_per_request=2,
            tasks=[], mode='repairs' if args.repairs else 'generation')

    def save():
        report['summary'] = summarize(report)
        temporary = path.with_suffix('.tmp'); temporary.write_text(json.dumps(report,indent=2)+'\n'); temporary.replace(path)

    save()
    try:
        if args.repairs and not report.get('seed_qualification_complete'):
            report['repair_freeze'] = '5eb6436a'
            report['seeds'] = {}
            # Qualify the entire fixed set before the first model request.
            for task in tasks:
                for language in ('surface','core'):
                    label = task['id']+'-'+language
                    source = (HERE/'repairs'/language/(task['id']+'.vive')).read_text()
                    directory = out/('seed-'+label)
                    if directory.exists():
                        raise RuntimeError('Interrupted seed qualification retained; use a fresh cohort directory before model work')
                    checked = grade(task,language,source,directory,args.lake)
                    feedback,truncated = feedback_text(checked['feedback'],directory)
                    report['seeds'][label] = dict(source=source,grade=checked,model_feedback=feedback,feedback_truncated=truncated)
                    save()
                    stage = ('surface-check-and-lower' if language=='surface' else 'core-load-check-export') if task['id']=='clamp' else 'reference'
                    assert not checked['accepted'] and checked['stage']==stage, (label,checked)
                    if task['id']!='clamp':
                        assert checked['feedback'].startswith('reference: input '), checked
                        assert all(c['exit_code']==0 and not c['timed_out'] for c in checked['commands'])
                    print('qualified seed '+label,flush=True)
            report['seed_qualification_complete'] = True; save()
        for index, task in enumerate(tasks):
            for language in (('surface','core') if index%2==0 else ('core','surface')):
                item = next((t for t in report['tasks'] if t['id']==task['id'] and t['language']==language), None)
                if item is None:
                    item = dict(id=task['id'], contract=task['contract'], language=language, attempts=[], accepted=False)
                    report['tasks'].append(item); save()
                if item.get('finished'):
                    continue
                if any('grade' not in attempt or 'model_feedback' not in attempt for attempt in item['attempts']):
                    raise RuntimeError('Interrupted grading retained; finish auditing that attempt before continuation')
                primer = (HERE/(language+'.md')).read_text()
                for number in range(len(item['attempts'])+1, 4):
                    request_dir = out/(task['id']+'-'+language+'-'+str(number))
                    # An orphaned request may have consumed tokens. Never silently retry it.
                    if request_dir.exists():
                        raise RuntimeError(f'Interrupted request retained at {request_dir.name}; inspect usage before a separately labeled continuation')
                    request_dir.mkdir()
                    seed = report.get('seeds',{}).get(task['id']+'-'+language)
                    text = prompt(primer, task, item['attempts'], seed)
                    print(f'{task["id"]}/{language} request {number}',flush=True)
                    result = ask(args.claude, text, request_dir)
                    response = result['provider'].get('result','')
                    if not isinstance(response,str): response = ''
                    attempt = dict(number=number, system=SYSTEM, prompt=text, response=response, **result)
                    source, normalization = source_text(response)
                    attempt.update(source=source, format_normalization=normalization,
                        visible_tokens={name:len(enc.encode(SYSTEM,disallowed_special=()))+len(enc.encode(text,disallowed_special=()))+
                            len(enc.encode(response,disallowed_special=())) for name,enc in encoders.items()})
                    item['attempts'].append(attempt); save()
                    if result['timed_out'] or result['exit_code'] or result['provider'].get('is_error') or not source.strip():
                        checked = dict(accepted=False, stage='provider-error', feedback='The request returned no successful source submission.')
                    else:
                        checked = grade(task, language, source, request_dir/'grade', args.lake)
                    attempt['grade'] = checked
                    attempt['model_feedback'],attempt['feedback_truncated'] = feedback_text(checked['feedback'],request_dir/'grade')
                    if checked['accepted']:
                        item.update(accepted=True, finished=True,
                            final_source_tokens={name:len(enc.encode(source,disallowed_special=())) for name,enc in encoders.items()})
                    save()
                    print(f'  {checked["stage"]}; provider tokens={attempt["usage"].get("total","unknown")}',flush=True)
                    if checked['stage']=='infrastructure-error':
                        raise RuntimeError('Infrastructure error; cohort stopped with all observations retained')
                    if item['accepted']:
                        break
                item['finished'] = True; save()
        report['status'] = 'complete'; save()
    except BaseException as error:
        report.update(status='interrupted', error=repr(error)); save(); raise


if __name__ == '__main__':
    main()
