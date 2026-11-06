"""Bounded approved captured-worker faults; no production request hooks."""
import argparse
import base64
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
from installation import HERE, FREEZE, COMPILER, capture, git, blob, canonical, write, require
from check import selection, verify_facts, same

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
BASELINE = 'eff28c08313aff05e133bcaa17e673047f3c84f8'
BOUNDARY = "            current = _decode(query, request['provider'], anchor, limits)\n"
HELPER = 'surface/tests/context/checked-snapshot/native/helper.vive'


def indented(code):
    return ''.join('            ' + line + '\n' for line in code.splitlines())


def fault_install(installed, output, before, after):
    """Approve the authored modified worker, then separately encode its bundle."""
    profile = json.loads((installed / 'profile.json').read_text())
    bundle = json.loads((installed / 'bundle.json').read_text())
    member = next(r for r in bundle['members'] if r['module'] == 'surface.tools.worker')
    original = base64.b64decode(member['source_b64'], validate=True)
    require(original.count(BOUNDARY.encode()) == 1, 'reviewed final-query boundary changed')
    modified = original.replace(BOUNDARY.encode(), (indented(before) + BOUNDARY + indented(after)).encode(), 1)
    require(modified != original, 'empty fault installation')
    approved = blob(modified)
    next(r for r in profile['members'] if r['module'] == 'surface.tools.worker')['blob'] = approved
    member['source_b64'] = base64.b64encode(modified).decode('ascii')
    output.mkdir(); write(output / 'profile.json', profile); write(output / 'bundle.json', bundle)
    (output / 'worker.py').write_bytes(modified)
    metadata = dict(installation=blob(canonical(profile)), original_worker_blob=blob(original),
                    approved_fault_worker_blob=approved, before_second_decode=before, after_second_decode=after,
                    original_installation=blob(canonical(json.loads((installed / 'profile.json').read_text()))))
    require(metadata['installation'] != metadata['original_installation'], 'fault reused baseline identity')
    write(output / 'manifest.json', metadata); return metadata


def fixtures(directory, source_bytes, provider_bytes, helper_bytes, kind):
    directory.mkdir(); a = directory / 'client-A.vive'; b = directory / 'client-B.vive'
    a.write_bytes(source_bytes); b.write_bytes(source_bytes); source = a
    pa = directory / 'provider-A.vive'; pb = directory / 'provider-B.vive'
    pa.write_bytes(provider_bytes); pb.write_bytes(provider_bytes); provider = pa
    if kind == 'source-alias':
        source = directory / 'asked.vive'; source.symlink_to(a.name)
    if kind == 'provider-alias':
        provider = directory / 'asked-provider.vive'; provider.symlink_to(pa.name)
    if kind == 'provider-import':
        require(helper_bytes.startswith(b'proc helper in x:word ok x err x\n'), 'valid checked helper header required')
        pa.write_bytes(b'import helper.vive\n' + provider_bytes)
        (directory / 'dep-A.vive').write_bytes(helper_bytes); (directory / 'dep-B.vive').write_bytes(helper_bytes)
        (directory / 'helper.vive').symlink_to('dep-A.vive')
    return source, provider


def controls(directory, lines):
    def edit(line, text):
        changed = list(lines); changed[line-1] = text
        return "Path(%r).write_text(%r, encoding='utf-8')" % (str(directory / 'client-A.vive'), '\n'.join(changed) + '\n')
    def retarget(name, target):
        return "Path(%r).unlink()\nPath(%r).symlink_to(%r)" % (str(directory / name), str(directory / name), target)
    protocol = "offered = dict(version=1, entry=current.entry, sources=[[n,t] for n,t in current.sources], interface=current.interface)\n"
    decode = "\ncurrent = checked_snapshot.decode_snapshot(request['provider'], offered, max_files=limits['provider_files'], max_bytes=limits['provider_bytes'])"
    def wire(code): return protocol + code + decode
    return [
        dict(id='F01-root-body', group='B04', select='relay-return', before=edit(17, '      total:Total := 1;'), reason='source-changed'),
        dict(id='F02-helper-body', group='B04', before=edit(52, '  return Ok(1);'), reason='source-changed'),
        dict(id='F03-Source-alias', group='B05', fixture='source-alias', before=retarget('asked.vive', 'client-B.vive'), reason='source-changed'),
        dict(id='F04-provider-bytes', group='B07', before="p=Path(%r)\np.write_bytes(b'\\n'+p.read_bytes())" % str(directory / 'provider-A.vive'), reason='provider-changed'),
        dict(id='F05-provider-alias', group='B07', fixture='provider-alias', before=retarget('asked-provider.vive', 'provider-B.vive'), reason='provider-changed'),
        dict(id='F06-provider-import', group='B08', fixture='provider-import', before=retarget('helper.vive', 'dep-B.vive') +
             "\nbaseline.check_bytes()\nPath(%r).write_text('passed-old-byte-check\\n')" % str(directory / 'old-byte-check.txt'), reason='provider-changed'),
        dict(id='F07-unused-procedure', group='B09', after=wire("offered['interface']['procedures'].append(dict(name='unselected',params=[],keyParams=[],orderParams=[],formals=[]))"), reason='provider-changed'),
        dict(id='F08-unknown-metadata', group='B09', after=wire("offered['interface']['x-review'] = dict(flag=True)"), reason='provider-changed'),
        dict(id='F09-true-to-one', group='B09', after=wire("p=next(p for p in offered['interface']['procedures'] if p['name']=='read_reader')\n_require(p['formals'][0]['entry'] is True, 'fault-precondition')\np['formals'][0]['entry']=1"), reason='provider-changed'),
        dict(id='F10-unselected-valueInput', group='B09', provider='retained', after=wire("p=next(p for p in offered['interface']['procedures'] if p['name']=='refuse_close_reader')\n_require(p['formals'][0]['name']=='resource' and p['formals'][0].get('valueInput') in (None,False), 'fault-precondition')\np['formals'][0]['valueInput']=True"), reason='provider-changed'),
        dict(id='F11-procedure-order', group='B09', after=wire("offered['interface']['procedures'].reverse()"), reason='provider-changed'),
        dict(id='F12-supplied-rejection-class', group='B10', before="raise sealed_query.ProviderRejected(b'', b'controlled class only; not actual Core exit65')", status='provider-rejected', reason='provider-rejected'),
        dict(id='F13-decoder-failure', group='B10', after="raise checked_snapshot.SnapshotUnavailable('snapshot-schema')", reason='snapshot-schema'),
        dict(id='F14-effective-limit', group='B13', before="limits['max_bindings']=0", reason='bridge-state-changed'),
        dict(id='F15-checked-model', group='B13', before="checked.domains['Count']=(0,4)", reason='stale-model'),
        dict(id='F16-descriptor-state', group='B15', before="dependencies['anchor']='controlled-wrong-anchor'", reason='bridge-state-changed')]


def filesystem(directory):
    rows = {}
    for path in sorted(directory.glob('*.vive')):
        rows[path.name] = dict(kind='symlink', target=os.readlink(path), canonical=str(path.resolve())) if path.is_symlink() else dict(kind='file', bytes=path.stat().st_size, blob=blob(path.read_bytes()))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('artifact', 'build-record', 'output'): parser.add_argument('--' + name, required=True, type=Path)
    parser.add_argument('--source-revision', required=True); args = parser.parse_args()
    require(Path(__file__).resolve() == ROOT / HERE / 'faults.py', 'promote the reviewed source-pinned driver first')
    out = args.output.absolute(); require(out.resolve() == out and not out.exists(), 'use a new canonical output directory'); out.mkdir(mode=0o700)
    guarded = [HERE, 'surface/tools/captured_loader.py', 'surface/tools/sealed_query.py', 'surface/tools/checked_snapshot.py']
    def guard():
        same(git(ROOT, 'rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        same(git(ROOT, 'status', '--porcelain', '--', *guarded), b'', 'dirty fault dependency')
        for name in ('installation.py', 'worker.py', 'profile_data.py'):
            same((ROOT / HERE / name).read_bytes(), git(ROOT, 'show', BASELINE + ':' + HERE + name), 'captured baseline dependency changed')
    guard(); base = out / 'base'; base.mkdir(); installed, baseline_metadata = capture(ROOT, BASELINE, base)
    raw_oracle = git(ROOT, 'show', FREEZE + ':' + HERE + 'oracle.json'); bridge = json.loads(raw_oracle)
    reference = bridge['source_oracle']; raw_source = git(ROOT, 'show', reference['git'] + ':' + reference['path'])
    require(blob(raw_source) == reference['blob'] == '3857e3ecd3d5bc88ff81efbd748c2cdad16d137f', 'wrong independent Source oracle')
    oracle = json.loads(raw_source); (out / 'bridge-oracle.json').write_bytes(raw_oracle); (out / 'source-oracle.json').write_bytes(raw_source)
    source_bytes = ('\n'.join(oracle['fixtures']['client.vive']) + '\n').encode('utf-8')
    providers = {kind: git(ROOT, 'show', COMPILER + ':' + bridge['providers'][kind]) for kind in ('ordinary', 'retained')}
    helper = git(ROOT, 'show', BASELINE + ':' + HELPER)
    artifact, record = args.artifact.resolve(strict=True), args.build_record.resolve(strict=True)
    approval = bridge['providers']['artifact']
    require(artifact.stat().st_size == approval['bytes'] and blob(artifact.read_bytes()) == approval['blob'] and
            blob(record.read_bytes()) == approval['record_blob'], 'wrong approved artifact/record')
    report = dict(status='running', producer=args.source_revision, baseline_revision=BASELINE, actors=[], variants=[], first_failure=None,
        limits='16 informed approved-worker fault variants plus unmodified baselines. B06 excluded. B09 is supplied observation protocol; '
               'forced ProviderRejected is not actual Core65. No inner-query process trace, public basis, native theorem or timing claim.')
    def save(): write(out / 'report.json', report)
    def invoke(directory, installation, metadata, request):
        directory.mkdir(); write(directory / 'request.json', request)
        argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []), str(installed / 'captured_loader.py'),
                str(installation / 'profile.json'), str(installation / 'bundle.json'), str(directory / 'request.json')]
        actor = dict(label=directory.relative_to(out).as_posix(), argv=argv, cwd=str(ROOT), environment=dict(LC_ALL='C',TZ='UTC'), outcome='attempted')
        report['actors'].append(actor); write(directory / 'process.json', actor); save()
        try: process = subprocess.run(argv, cwd=ROOT, env=actor['environment'], capture_output=True, timeout=600)
        except BaseException as error:
            (directory / 'stdout.bin').write_bytes(getattr(error,'stdout',b'') or b''); (directory / 'stderr.bin').write_bytes(getattr(error,'stderr',b'') or b'')
            actor['outcome'] = type(error).__name__; write(directory / 'process.json', actor); save(); raise
        (directory / 'stdout.bin').write_bytes(process.stdout); (directory / 'stderr.bin').write_bytes(process.stderr)
        actor.update(outcome='completed', returncode=process.returncode); write(directory / 'process.json', actor); save()
        require(process.returncode == 0 and not process.stderr and process.stdout.count(b'\n') == 1 and
                process.stdout.endswith(b'\n') and len(process.stdout) <= 16384, 'captured worker/frame failed')
        reply = json.loads(process.stdout); same((reply['status'], reply['installation'], reply['configured_members']),
            ('ok', metadata['installation'], 38), 'wrong captured fault installation')
        same([reply['runtime'][k] for k in ('isolated','no_site','dont_write_bytecode','optimize')], [1,1,1,sys.flags.optimize], 'wrong worker mode')
        return reply['result']
    save()
    try:
        # Paths are embedded in approved worker source, never added to client requests.
        specifications = controls(Path('/unused'), oracle['fixtures']['client.vive'])
        require(len(specifications) == 16, 'changed fault inventory')
        for template in specifications:
            guard(); directory = out / template['id']
            case = next(c for c in controls(directory, oracle['fixtures']['client.vive']) if c['id'] == template['id'])
            source, provider = fixtures(directory, source_bytes, providers[case.get('provider','ordinary')], helper, case.get('fixture','plain'))
            name = case.get('select','open-ok'); state = next(s for s in bridge['source_oracle']['expected_states'] if s['select']==name)
            request = dict(schema='internal-captured-bridge-request/1', source=str(source), provider=str(provider),
                           artifact=str(artifact), build_record=str(record), selection=selection(oracle,name))
            before = filesystem(directory); positive = invoke(directory / 'baseline', installed, baseline_metadata, request)
            same(positive['status'], 'collected-internal-captured-bridge', 'positive precondition failed')
            verify_facts(positive['facts'], state, oracle, source.resolve(strict=True))
            same(filesystem(directory), before, 'unmodified baseline changed its fixture')
            if case['group'] == 'B08':
                same([row['canonical'] for row in positive['dependencies']['provider']['files']],
                     [str(provider), str(directory / 'dep-A.vive')], 'actual wrapper/helper closure not admitted')
            fault = directory / 'fault-installation'; metadata = fault_install(installed, fault, case.get('before',''), case.get('after',''))
            actual = invoke(directory / 'fault', fault, metadata, request)
            same((actual['status'], actual['reason']), (case.get('status','unavailable'), case['reason']), 'wrong fault cause')
            same(actual['core_admission'], 'not-run', 'query admitted generated client')
            require(not {'facts','dependencies','descriptor'}.intersection(actual), 'late failure leaked partial facts/descriptor')
            after = filesystem(directory)
            if case['group'] in ('B04','B05','B07','B08'): require(before != after, 'filesystem fault did not occur')
            else: same(after, before, 'protocol/state fault changed source/provider files')
            if case['group'] == 'B08': same((directory / 'old-byte-check.txt').read_text(), 'passed-old-byte-check\n', 'old canonical byte check did not pass')
            report['variants'].append(dict(id=case['id'], group=case['group'], expected_reason=case['reason'],
                baseline='passed', fault='passed', installation=metadata, filesystem_before=before, filesystem_after=after,
                classification='actual-filesystem-with-real-final-query' if case['group'] in ('B04','B05','B07','B08') else
                'supplied-observation-protocol' if case['group']=='B09' else 'trusted-captured-state-or-failure-control'))
            guard(); save()
        require(len(report['variants']) == 16 and len(report['actors']) == 32, 'incomplete bounded faults')
        report['status'] = 'passed-bounded-captured-bridge-faults'; save()
    except BaseException as error:
        report.update(status='failed', first_failure=dict(type=type(error).__name__, message=str(error))); save(); raise


if __name__ == '__main__': main()
