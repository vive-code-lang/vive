#!/usr/bin/env python3
"""Screen symmetric snapshot delivery without installing a context cache."""
import argparse
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))


def compact(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False)


def revision(files):
    return subprocess.check_output(['git', 'hash-object', '--stdin'],
        input=compact(files).encode(), cwd=ROOT).decode().strip()


def write_files(directory, files):
    for name, text in files.items():
        assert Path(name).name == name and name.endswith('.vive')
        (directory/name).write_text(text)


def patch_between(before, after):
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        for label, files in (('old', before), ('new', after)):
            (root/label).mkdir(); write_files(root/label, files)
        result = subprocess.run(['git', 'diff', '--no-index', '--no-ext-diff', '--no-renames',
            '--src-prefix=a/', '--dst-prefix=b/', 'old', 'new'], cwd=root, text=True, capture_output=True)
        assert result.returncode in (0, 1) and not result.stderr, result.stderr
        return result.stdout


def encode(mode, before, after, entries):
    current = revision(after)
    if mode.startswith('batch') or mode == 'snapshot':
        return dict(read=entries), dict(revision=current, files=after)
    base = None if before is None else revision(before)
    request = dict(read=entries, since=base)
    if mode == 'delta':
        previous = {} if before is None else before
        reply = dict(base=base, revision=current,
            files={name:text for name, text in after.items() if previous.get(name)!=text},
            removed=sorted(previous.keys()-after.keys()))
    else:
        reply = dict(base=base, revision=current,
                     patch=None if before is None else patch_between(before, after))
        if before is None:
            reply['files'] = after
    return request, reply


def reconstruct(mode, before, reply):
    if mode.startswith('batch') or mode == 'snapshot':
        result = dict(reply['files'])
    else:
        assert reply['base'] == (None if before is None else revision(before)), 'wrong base'
        if mode == 'delta':
            result = {} if before is None else dict(before)
            for name in reply['removed']:
                assert name in result
                del result[name]
            result.update(reply['files'])
        elif before is None:
            assert reply['patch'] is None
            result = dict(reply['files'])
        elif not reply['patch']:
            result = dict(before)
        else:
            with tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary); write_files(root, before)
                applied = subprocess.run(['git', 'apply', '-p2'], cwd=root,
                    input=reply['patch'], text=True, capture_output=True)
                assert applied.returncode == 0, applied.stderr
                result = {p.name:p.read_text() for p in root.glob('*.vive')}
    assert revision(result) == reply['revision'], 'reconstructed revision differs'
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    trace_file = json.loads((HERE/'traces.json').read_text())
    cards = json.loads((HERE/'cards.json').read_text())
    study_path = ROOT/trace_file['source_study']; study = json.loads(study_path.read_text())
    assert study['status'] == 'passed'
    sources, inputs, qualifications = {}, {study_path, *HERE.glob('*.py'), *HERE.glob('*.md'), *HERE.glob('*.json')}, {}
    rows = study['source_counts']['cl100k_base'][-1]['arms']
    for arm in trace_file['arms']:
        qualification = study['qualifications'][arm]; qualifications[arm] = qualification
        files = {}
        for relative in rows[arm]['files']:
            path = ROOT/relative; inputs.add(path)
            assert path.read_bytes() == subprocess.check_output(['git', 'show',
                qualification['execution_source']+':'+relative], cwd=ROOT)
            name = path.stem+'.vive'
            assert name not in files
            files[name] = path.read_text()
        assert len([n for n in files if n.startswith('client')]) == 8
        changed = dict(files); old, new = trace_file['edits']['core' if arm.startswith('core-') else 'surface']
        affected = [name for name, source in files.items() if old in source]
        assert len(affected) == (8 if arm.endswith('flat') else 1)
        for name in affected:
            assert files[name].count(old) == 1
            changed[name] = files[name].replace(old, new)
        sources[arm] = [files, changed]
    relative_inputs = sorted(p.relative_to(ROOT).as_posix() for p in inputs)
    subprocess.check_output(['git', 'ls-files', '--error-unmatch', '--', *relative_inputs], cwd=ROOT)
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode == 0
    base = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    report = dict(status='running', freeze_commit='f29cb92c', source=base,
        core_tools_built_from=args.core_tools_built_from, inputs=relative_inputs,
        qualifications=qualifications, source_checks=[], traces=[], controls=[])

    def save():
        args.output.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.output.with_suffix('.tmp')
        temporary.write_text(json.dumps(report, indent=2)+'\n'); temporary.replace(args.output)

    def view(arm, version, clients):
        files = sources[arm][version]
        names = {f'client{client}.vive' for client in clients}
        names.update(name for name in files if not name.startswith('client'))
        return {name:files[name] for name in sorted(names)}

    encodings = {name:tiktoken.get_encoding(name) for name in ('cl100k_base', 'o200k_base')}
    save()
    try:
        for arm, versions in sources.items():
            for version, files in enumerate(versions):
                with tempfile.TemporaryDirectory() as temporary:
                    root = Path(temporary); write_files(root, files)
                    for client in range(1, 9):
                        tool = ROOT/('core/.lake/build/bin/vive' if arm.startswith('core-') else 'surface/vive')
                        result = subprocess.run([tool, 'check', root/f'client{client}.vive'],
                            cwd=ROOT/'core', text=True, capture_output=True, timeout=60)
                        assert result.returncode == 0, (arm, version, client, result.stderr)
                        report['source_checks'].append(dict(arm=arm, version=version, client=client,
                            exit_code=result.returncode, stdout=result.stdout, stderr=result.stderr))
                save()
        for trace in trace_file['traces']:
            for arm in trace_file['arms']:
                for mode in ('snapshot', 'batch-segment', 'batch-project', 'delta', 'patch'):
                    card = cards[mode if mode in ('delta', 'patch') else 'snapshot']
                    before = None; events = []; transmissions = 0
                    for segment in trace['segments']:
                        if segment['reset']:
                            before = None; events.append(dict(kind='card', payload=card))
                        groups = ([segment['clients']] if mode.startswith('batch')
                                  else [[client] for client in segment['clients']])
                        for clients in groups:
                            wanted = list(range(1, 9)) if mode=='batch-project' else clients
                            after = view(arm, segment['version'], wanted)
                            request, reply = encode(mode, before, after, [f'client{n}.vive' for n in wanted])
                            rebuilt = reconstruct(mode, before, reply)
                            assert rebuilt == after
                            before = rebuilt; transmissions += 1
                            events.append(dict(kind='exchange', payload=[request, reply]))
                    counts = {}
                    for name, encoding in encodings.items():
                        count = lambda event:len(encoding.encode(compact(event['payload']), disallowed_special=()))
                        totals = {kind:sum(count(e) for e in events if e['kind']==kind) for kind in ('card', 'exchange')}
                        counts[name] = dict(**totals, total=sum(totals.values()))
                    report['traces'].append(dict(trace=trace['id'], arm=arm, mode=mode,
                        transmissions=transmissions, reconstructed=True, counts=counts, events=events))
                save()
        before = view('direct-name', 0, [1]); after = view('direct-name', 1, [2])
        _, original = encode('delta', before, after, ['client2.vive'])
        for name in trace_file['negative_controls']:
            reply = copy.deepcopy(original)
            if name == 'wrong-base': reply['base'] = '0'*40
            elif name == 'omitted-changed-dependency': del reply['files']['policy.vive']
            else: del reply['files']['client2.vive']
            try:
                reconstruct('delta', before, reply)
            except AssertionError:
                report['controls'].append(dict(id=name, rejected=True))
            else:
                raise AssertionError('corrupt snapshot accepted: '+name)
        assert base == subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
        assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode == 0
        report.update(status='passed', tokenizer='tiktoken '+tiktoken.__version__,
            source_checks_count=len(report['source_checks']),
            limits=['Packet calculator only; no installed cache, agent trial or model-cache discount.',
                'Batch-segment has favorable knowledge of future requests until an edit/reset.',
                'Cards and exchanges count; language teaching, provider framing, reasoning and repairs do not.',
                'Original and changed sources pass actual checkers; no fresh native execution is claimed.',
                'Exact read-only snapshot reconstruction is not an interrupted-read or stale-edit proof.'])
        save(); print('PASS:', len(report['traces']), 'trace treatments;', len(report['source_checks']), 'source checks')
    except Exception as error:
        report.update(status='failed', error=str(error)); save(); raise


if __name__ == '__main__':
    main()
