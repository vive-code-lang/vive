"""Offline downloaded receipt-reader audit. Never imports or executes a worker."""
import argparse
import base64
import hashlib
import json
import re
from pathlib import Path, PurePosixPath

WORKER = 'eff28c08313aff05e133bcaa17e673047f3c84f8'
COMPILER = '80f26bfb8033e367f12ff4247b03d3bd09d3458b'
REVISIONS = {'01': '489f2e0ec', '02': '4728a1571'}
REFUSALS = {'C01': ('provider-rejected', 'provider-rejected'),
            'C02': ('unavailable', 'query-session'),
            'C04': ('unavailable', 'query-artifact-mismatch'),
            'C05': ('unavailable', 'query-approval'),
            'C06': ('unavailable', 'captured-member-approval'),
            'C07': ('unavailable', 'unavailable-budget')}


def need(value, message):
    if not value: raise ValueError(message)


def canonical(value, ascii=False):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=ascii, allow_nan=False).encode('ascii' if ascii else 'utf-8')


def same(actual, expected, message):
    if isinstance(actual, bytes) or isinstance(expected, bytes):
        need(type(actual) is bytes and type(expected) is bytes and actual == expected, message)
        return
    need(canonical(actual) == canonical(expected), message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def installation(directory, approval, base=None, original_metadata=False):
    profile, bundle, metadata = [read(directory / name) for name in ('profile.json', 'bundle.json', 'manifest.json')]
    same(sorted(profile),['entrypoint','members','namespaces','schema'],'profile shape differs')
    same(profile['schema'],'vive-captured-profile/1','profile schema differs')
    identity = blob(canonical(profile, ascii=True))
    same(metadata['installation'], identity, 'profile identity mismatch')
    same(metadata['bootstrap_blob'],approval['bootstrap_blob'],'bootstrap origin differs')
    rows = {row['module']: row for row in profile['members']}
    sources = {row['module']: base64.b64decode(row['source_b64'], validate=True) for row in bundle['members']}
    same([len(profile['members']),len(bundle['members']),len(metadata['members'])],[38,38,38],'duplicate or extra installation rows')
    same(len(rows), 38, 'wrong installation size'); same(sorted(rows), sorted(sources), 'bundle/profile members differ')
    same(profile['namespaces'], ['surface', 'surface.tools'], 'wrong namespaces')
    same(profile['entrypoint'], 'surface.tools.worker', 'wrong entry point')
    manifest = {row['module']: row for row in metadata['members']}
    same(sorted(rows), sorted(manifest), 'manifest members differ')
    changed = metadata.get('change')
    if not changed:same(metadata['producing_revision'],WORKER,'base capture revision differs')
    for name, row in rows.items():
        same(row['blob'], blob(sources[name]), 'bundle bytes not approved by profile')
        same(manifest[name]['blob'], row['blob'], 'manifest bytes mismatch')
        expected = approval['members'][name]
        same((row['path'], row['package']), (expected['logical'], expected['package']), 'logical mapping differs')
        if not changed or name != changed['module']:
            same(row['blob'], expected['blob'], 'unchanged member not original approved object')
            for key in ('git','physical','logical'):same(manifest[name][key],expected[key],'unchanged origin differs')
        else:
            same(row['blob'], changed['approved_blob'], 'variant approval differs')
            same(changed['original_blob'], expected['blob'], 'variant original differs')
            same((directory / 'changed-member.py').read_bytes(), sources[name], 'retained variant source differs')
            if original_metadata:
                same(manifest[name]['git'], expected['git'], 'original stale-origin receipt changed')
                same(metadata['producing_revision'], WORKER, 'original capture label changed')
            else:
                need('git' not in manifest[name] and 'physical' not in manifest[name], 'variant still claims original Git source')
                same(manifest[name]['original_origin'], {k: expected[k] for k in ('git', 'physical', 'blob')}, 'variant origin differs')
                same(manifest[name]['variant_source'], 'changed-member.py', 'variant source label differs')
                same(metadata['original_capture_revision'], WORKER, 'variant capture label differs')
    if base is not None:
        differences = [name for name in rows if sources[name] != base['sources'][name]]
        same(differences, [changed['module']], 'variant changed more than one member')
    return dict(identity=identity, rows=rows, sources=sources, metadata=metadata)


def facts(source, oracle, selection):
    selected = oracle['selections'][selection]; fn_name = selected['function']; fn = oracle['functions'][fn_name]
    function = dict(file=source, ordinal=fn['ordinal'], name_span=fn['name_span'], name=fn_name)
    owner_row = oracle['bindings']['relay.owner']
    owner = dict(function=function, ordinal=owner_row['ordinal'], name_span=owner_row['span'],
                 name=owner_row['name'], type=owner_row['type'], mode='edit')
    retained = selection == 'relay-return'
    return dict(status='collected-internal', site=dict(function=function, ordinal=selected['statement'],
        head_span=selected['head_span'], kind='return'), live=[owner] if retained else [], loop=None,
        function_return_requires=[owner] if retained else [], name_resolution={}, bindings=[owner] if retained else [],
        trap_duty=[dict(owner=owner, action='retain-to-caller', authority='retained-input')] if retained else [],
        domains=dict(Code=[0,63], Total=[0,255]), return_contract=dict(Result=['Total','Code']), core_admission='not-run',
        boundary='Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.')


def descriptor(request, installed, source_bytes, provider_bytes):
    source, provider = request['source'], request['provider']
    def file_row(path, raw, **extra): return dict(canonical=path, bytes=len(raw), blob=blob(raw), **extra)
    return dict(kind='internal-captured-bridge-dependencies/1', public_revision=False,
        capture=dict(installation=installed['identity'], member_count=38, compiler_revision=COMPILER,
            source_bytes=sum(map(len, installed['sources'].values())),
            objects=sorted([[name,row['blob']] for name,row in installed['rows'].items()])),
        source=dict(requested=source, canonical_entry=source, files=[file_row(source,source_bytes,logical=source)]),
        provider=dict(requested=provider, canonical_entry=provider, files=[file_row(provider,provider_bytes)],
            interface_blob='9873411f6c41adafcd74cb4395338108270662a5', interface_bytes=1022),
        query=dict(artifact_blob='720751b17e2af30bb204c480952f007eec9962aa', artifact_bytes=37839408,
            build_record_blob='94f750fb6cdd88930206e962e282fb6b2fd83474', historical_build='540c6c0c66f4e9baa93104aa3425f636ea90939b',
            historical_Core_tree='babafb062254710ec3592f853e8a8a4b1271777b', checked_queries=2,
            requested_artifact=request['artifact'], requested_build_record=request['build_record'],
            authority='captured profile literals; same sealed read-only FD for both queries'),
        selection=request['selection'], source_profile='readonly-bytes',
        source_graph_limits=dict(modules=32, bytes=262144, depth=16, per_file_bytes=65536),
        limits=dict(max_bindings=32,max_walk_entries=8192,provider_files=128,provider_bytes=4194304,
                    query_stdout=33554432,query_stderr=65536,query_seconds=120), anchor=str(PurePosixPath(source).parent),
        trust='Separate trusted loader/bootstrap, Python/stdlib, kernel exec/seals, dynamic runtime and source filesystem; '
              'historical build assertion is not source equivalence; no public basis or runtime/native theorem')


def audit_run(directory, mode, sequence, approval, oracle, frozen_cases, provider_bytes):
    report = read(directory / 'report.json'); cases = read(directory / 'combined-cases.json')
    same(cases, frozen_cases, 'frozen combined oracle differs')
    same(read(directory/'source-oracle.json'),oracle,'run Source oracle differs')
    need(report['source_revision'].startswith(REVISIONS[sequence]), 'wrong producing revision')
    same(report['worker_revision'], WORKER, 'wrong frozen worker')
    same((report['status'],report['first_failure']), ('passed-seven-combined-captured-bridge-causes',None), 'run did not pass')
    same([c['id'] for c in report['cases']], list(REFUSALS)[:2]+['C03']+list(REFUSALS)[2:], 'wrong case inventory')
    expected_labels = [f'C0{i}/{phase}' for i in range(1,8) for phase in (['baseline','observed-baseline','offered'] if i==7 else ['baseline','offered'])]
    same([a['label'] for a in report['actors']], expected_labels, 'wrong actor inventory')
    base = installation(directory/'base/installation', approval)
    same(blob((directory/'base/installation/captured_loader.py').read_bytes()),approval['bootstrap_blob'],'bootstrap bytes differ')
    source_bytes = ('\n'.join(oracle['fixtures']['client.vive'])+'\n').encode()
    by_label = {}; original_issues = []
    for actor in report['actors']:
        case_id, phase = actor['label'].split('/'); case = directory/case_id
        same(read(case/phase/'process.json'),actor,'actor/process receipt mismatch')
        same((actor['outcome'],actor['returncode'],actor['environment']),('completed',0,dict(LC_ALL='C',TZ='UTC')),'process failed')
        stdout=(case/phase/'stdout.bin').read_bytes(); same((case/phase/'stderr.bin').read_bytes(),b'','unexpected worker stderr')
        need(stdout.endswith(b'\n') and stdout.count(b'\n')==1 and len(stdout)<=16384,'bad complete reply framing')
        reply=json.loads(stdout); request=read(case/phase/'request.json')
        use_variant = case_id in ('C01','C02','C06','C07') and phase!='baseline'
        installed=installation(case/'variant',approval,base,sequence=='01') if use_variant else base
        if use_variant and sequence=='01': original_issues.append(actor['label']+': original variant bytes retain stale Git-origin labels')
        same((reply['status'],reply['installation'],reply['configured_members']),('ok',installed['identity'],38),'wrong outer installation')
        same([reply['runtime'][k] for k in ('isolated','no_site','dont_write_bytecode','optimize')],[1,1,1,int(mode=='optimized')],'wrong runtime mode')
        old_case=PurePosixPath(request['source']).parent
        same(old_case.name,case_id,'request Source path names another case')
        same(PurePosixPath(request['source']).name,'client.vive','wrong requested source')
        same(request['provider'],str(old_case/'provider.vive'),'wrong requested provider')
        old_install=old_case/'variant' if use_variant else old_case.parent/'base/installation'
        same(actor['argv'][-3:],[str(old_install/'profile.json'),str(old_install/'bundle.json'),str(old_case/phase/'request.json')],'process did not use selected recorded profile/bundle/request')
        result=reply['result']; by_label[actor['label']]=(request,result)
        positive=phase!='offered' or case_id=='C03'
        selection='open-err' if case_id=='C07' else 'relay-return'; selected=oracle['selections'][selection]; fn=oracle['functions'][selected['function']]
        same(request['selection'],dict(function=fn['ordinal'],function_span=fn['name_span'],statement=selected['statement'],head_span=selected['head_span']),'selection differs')
        same((case/'client.vive').read_bytes(),source_bytes,'Source fixture differs')
        if positive:
            expected=dict(status='collected-internal-captured-bridge',facts=facts(request['source'],oracle,selection),
                dependencies=descriptor(request,installed,source_bytes,provider_bytes), query_admission='checked-provider-observations',core_admission='not-run',public_basis=False)
            same(result,expected,'whole positive facts/descriptor mismatch')
        else:
            status,reason=REFUSALS[case_id];same(result,dict(status=status,reason=reason,core_admission='not-run'),'wrong refusal or leaked facts')
    for row in report['cases']:
        same((row['baseline'],row['offered']),('passed','passed'),'case not complete')
        same(row['group'],next(c['group'] for c in frozen_cases['cases'] if c['id']==row['id']),'case group differs')
        installed=installation(directory/row['id']/'variant',approval,base,sequence=='01') if row['id'] in ('C01','C02','C06','C07') else base
        same(row['installation'],installed['identity'],'report names different offered installation')
        baseline_request=by_label[row['id']+'/baseline'][0];offered_request=by_label[row['id']+'/offered'][0]
        expected_request=dict(baseline_request);old_case=PurePosixPath(baseline_request['source']).parent
        if row['id']=='C04':expected_request['artifact']=str(old_case/'damaged.elf')
        if row['id']=='C05':expected_request['build_record']=str(old_case/'changed-record.json')
        if row['id']=='C07':expected_request['limits']=dict(max_walk_entries=2)
        same(offered_request,expected_request,'request mutation differs from frozen cause')
    same(by_label['C07/observed-baseline'][0],by_label['C07/baseline'][0],'observed positive request differs')
    same(by_label['C03/offered'][1],by_label['C03/baseline'][1],'captured A changed under checkout B')
    same(read(directory/'C03/ordinary-process.json')['returncode'],1,'ordinary import did not fail')
    need(b'mutable-checkout-B-sentinel' in (directory/'C03/ordinary-stderr.bin').read_bytes(),'ordinary import sentinel missing')
    checkout=directory/'C03/mutable-checkout'
    need(not (checkout/'surface/compiler/inference.py').exists(),'fake checkout did not delete inference')
    same((checkout/'surface/compiler/ownership.py').read_bytes(),b"raise RuntimeError('mutable-checkout-B-sentinel')\n",'wrong poisoned checkout')
    for name,row in base['rows'].items():
        if name.startswith('surface.compiler') and name not in ('surface.compiler.ownership','surface.compiler.inference'):
            same((checkout/row['path']).read_bytes(),base['sources'][name],'unrelated fake-checkout member changed')
    same((directory/'C01/inner-status.txt').read_text(),'65','not retained actual Core65')
    diagnostic=(directory/'C01/inner-stdout.bin').read_bytes()+(directory/'C01/inner-stderr.bin').read_bytes()
    need(all(word in diagnostic for word in (b'unknown slot',b'missing')),'wrong actual Core65 diagnostic')
    invalid=b'proc broken in x:word ok x err x\n  set missing 0\n  return ok\nend\n'
    same((directory/'C01/provider.vive').read_bytes(),invalid,'wrong rejected provider body')
    for i in range(2,8):same((directory/f'C0{i}/provider.vive').read_bytes(),provider_bytes,'ordinary provider changed')
    same((directory/'C07/selected-entry.txt').read_bytes(),b'selected-entry-observed\n','late budget marker absent')
    same(by_label['C07/offered'][0].get('limits'),dict(max_walk_entries=2),'wrong real walk budget')
    patch=read(directory/'C04/artifact-mutation.json')
    same({k:patch[k] for k in ('original_blob','offered_blob','bytes','offset','old','new')},
        dict(original_blob='720751b17e2af30bb204c480952f007eec9962aa',offered_blob='55933b45331425f70411763ab5b2aed48e005777',bytes=37839408,offset=37839407,old=0,new=1),'wrong retired-artifact reconstruction receipt')
    need(not (directory/'C04/damaged.elf').exists(),'retired native duplicate unexpectedly packaged')
    changed_record=(directory/'C05/changed-record.json').read_bytes()
    need(changed_record.endswith(b'\n') and blob(changed_record[:-1])=='94f750fb6cdd88930206e962e282fb6b2fd83474','wrong changed build record')
    same(json.loads(changed_record),json.loads(changed_record[:-1]),'build record parsed meanings changed')
    return dict(run=directory.name,actors=15,positive_replies=9,status='passed-downloaded-receipt-reader-audit',original_metadata_issues=original_issues,
        limits='No worker/query execution or relocated native replay. C04 bytes are retired; only exact reconstruction receipt checked. Inner65 is a retained pass-through executor observation, not a new independent process count.')


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=Path,required=True);parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    root=args.root.resolve(strict=True);approval=read(root/'oracles/approved-base.json');oracle=read(root/'oracles/source-oracle.json');cases=read(root/'oracles/combined-cases.json')
    same(blob((root/'oracles/source-oracle.json').read_bytes()),'3857e3ecd3d5bc88ff81efbd748c2cdad16d137f','wrong independent Source oracle')
    same([(c['id'],c['status'],c.get('reason')) for c in cases['cases']],[(f'C0{i}',*REFUSALS[f'C0{i}']) if i!=3 else ('C03','collected-internal-captured-bridge',None) for i in range(1,8)],'frozen seven statuses changed')
    provider=(root/'oracles/ordinary-provider.vive').read_bytes();same(blob(provider),'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614','wrong ordinary provider')
    results=[audit_run(root/(mode+'-'+seq),mode,seq,approval,oracle,cases,provider) for seq in ('01','02') for mode in ('normal','optimized')]
    before=root/'source-io-before-01';same(read(before/'process.json')['returncode'],1,'original IO run status differs')
    stderr=(before/'stderr.txt').read_text()
    same(re.findall(r"^FAIL: .*\(case='(IO\d+)'\)$",stderr,re.MULTILINE),['IO03','IO04','IO05','IO06'],'original four FIFO subtests differ')
    need('FAILED (failures=4)' in stderr,'original unittest result differs')
    same(read(before/'interpretation.json')['cases'],['IO03','IO04','IO05','IO06'],'original interpretation differs')
    qualified=root/'source-io-qualified-01'
    for name,count in (('full-normal',1788),('modules-optimized',68)):
        process=read(qualified/(name+'.process.json'));stderr=(qualified/(name+'.stderr')).read_text()
        same((process['returncode'],process['source_revision']),(0,'f9a350ab1e610b29d0e1f2b9836c485315d3cc37'),'wrong completed Source IO qualification')
        need(re.search(r'Ran '+str(count)+r' tests in [0-9.]+s\n\nOK\s*$',stderr) is not None,'qualification did not finish OK')
    need('test_frozen_source_file_availability (test_module_io.ModuleSourceIO.test_frozen_source_file_availability) ... ok' in (qualified/'modules-optimized.stderr').read_text(),'IO receiver not run')
    same([c['id'] for c in read(root/'oracles/io-cases.json')['cases']],['IO0'+str(i) for i in range(1,10)],'nine IO cases changed')
    mock_source=(root/'oracles/test_pattern_providers.py').read_text()
    need("failure = subprocess.TimeoutExpired(['git'],180,output='partial stdout',stderr='partial stderr')" in mock_source and "patch.object(p,'run_process',side_effect=failure)" in mock_source,'expected mocked timeout source not retained')
    need("TimeoutExpired: Command '['git']' timed out after 180 seconds" in (qualified/'full-normal.stderr').read_text(),'expected mocked-timeout log line differs')
    result=dict(status='passed-offline-downloaded-receipt-reader-audit',runs=results,execution='not-run; relocated workers contain original scratch paths',
        source_io=dict(original_four_timeouts='retained counterexamples; no diagnostic-string occurrence count',full_normal_tests=1788,optimized_module_tests=68,IO_subcases=9,
            intentional_stderr='Full normal contains the retained mocked git TimeoutExpired message; return0 and final1788/OK establish the suite result. No actual failed Git job inferred.'))
    need(not args.output.exists(),'use a fresh audit output path');args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
