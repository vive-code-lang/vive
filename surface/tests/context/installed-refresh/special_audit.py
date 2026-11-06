"""Audit saved cache/framing5 and AP5+comparison per mode.

Only reads retained files and uses the companion auditor's pure helpers. No Git,
compiler, captured-code, marshal/pyc execution, process or query is performed.
Root owns promotion/qualification; future authored commits use Conventional Commits.
"""
import base64
from copy import deepcopy
from pathlib import PurePosixPath
import stat

HERE = 'surface/tests/context/installed-refresh/'
BRIDGE = 'surface/tests/context/captured-bridge/'
SOURCE = 'be4bb1f19c9093c6bd3a8474bd6615231625621b'
PRODUCER = '9d512f819433c0e798ecc391c69c4c21acd275db'
APPROVAL = '63601a853ed65ed45521d780369a0ae8f788be77'
APPROVAL_BLOB = '36d4de171d281f3aa4d15aff77971b02d1aaf53a'
CONTRACT = 'a36bd7337cf504500730355e71ad0d234a2e6f88'
BASELINE = 'eff28c08313aff05e133bcaa17e673047f3c84f8'
READER = 'e53031890cf3d1091eb92e395b5bd0a898a0a84b'
COMPILER_A = '80f26bfb8033e367f12ff4247b03d3bd09d3458b'
INSTALLATION = 'a57801d2cec8831db44bc567f965162e8f57142f'
OLD_INSTALLATION = 'bf04ac31e5b44b95e4e51bc031588f1fae2d4142'
WORKER = 'surface.tools.worker'
POLICY = 'surface.tools.profile_data'
OLD_POLICY = '0d31c2df86072238ad51b03369d315d7238dfad6'
BOUNDARY = "            current = _decode(query, request['provider'], anchor, limits)\n"
MARKER = b'before-second-decode-loader-mutated\n'
OLD_MEMBERS = [
    ('modules', '7424d57c541b777737726a9f50a50e368fbcb0c9', 29486),
    ('count_iteration', 'faaa0ac95756fbeb269f55ab177187ed68d65f09', 8141),
    ('failure_scopes', '4187a2870726fe9ae09a2134da38f550872d0eda', 14643),
]
# Retained CPython3.12.7 fixture objects, not language-answer derivations. The
# complete objects are checked without unmarshalling or running their bytecode.
PYC = [('08990a38cc1ffc2d22b30d63cddd7b2ddbe2c1b1', 9175),
       ('3c024841e4b4b23778e21c87f939dad3fbfd1fa2', 9178)]
AP_WORKERS = ['7bd4d8b0f9a162e4c92e16ae8c40b82dc487f278',
              '515060a58d335c328438f496240e1670eccf837e']


def _selection(oracle, name):
    row = oracle['selections'][name]; fn = oracle['functions'][row['function']]
    return dict(function=fn['ordinal'], function_span=fn['name_span'], statement=row['statement'], head_span=row['head_span'])


def _request(base, source, selected):
    native = base.parent.parent.parent/'.local/object-model-research/captured-query-real-normal-01/inputs'
    return dict(schema='internal-captured-bridge-request/1', source=str(source), provider=str(base/'provider.vive'),
        artifact=str(native/'declarations.elf'), build_record=str(native/'build-record.json'), selection=selected)


def _runtime(mode):
    return dict(implementation='cpython', version=[3,12,7], isolated=1, no_site=1, dont_write_bytecode=1,
        optimize=mode, filesystem_encoding='utf-8', xoptions={}, warnoptions=[],
        import_paths=['/usr/lib/python312.zip','/usr/lib/python3.12','/usr/lib/python3.12/lib-dynload'],
        flags=dict(bytes_warning=0,debug=0,dev_mode=False,dont_write_bytecode=1,hash_randomization=1,
            ignore_environment=1,inspect=0,int_max_str_digits=4300,interactive=0,isolated=1,n_fields=18,
            n_sequence_fields=18,n_unnamed_fields=0,no_site=1,no_user_site=1,optimize=mode,quiet=0,
            safe_path=True,utf8_mode=1,verbose=0,warn_default_encoding=0))


def _loaded(reply, members, s):
    loaded = reply['loaded_members']
    s.need(type(loaded) is list and all(type(n) is str for n in loaded), 'special loaded inventory malformed')
    s.same(loaded, sorted(set(loaded)), 'special loaded inventory duplicated/reordered')
    required = {WORKER,POLICY,'surface.tools.checked_snapshot','surface.tools.sealed_query',
        'surface.compiler.modules','surface.compiler.authored_sites','surface.compiler.core_calls',
        'surface.compiler.custody_facts','surface.compiler.model','surface.compiler.profiles'}
    s.need(required <= set(loaded) <= set(members), 'special missing/unapproved loaded member')


def _helpers(directory, report, script, s):
    self_blob = {'cache_framing.py':'ec081ce8baa7e10ce75bb904abc5634e13d656e1',
                 'faults.py':'b38c3587a07de69e28cbd9a2aaef13ba3ccdd962'}[script]
    s.same(s.blob((directory/'used-source'/SOURCE/HERE/script).read_bytes()), self_blob, 'special producer bytes changed')
    first = [(SOURCE,HERE+script,self_blob)] if script == 'cache_framing.py' else [
        ('7326903ae22efde737730e3f5a68f86f0c504d96',HERE+'io.py','e72541607a612c6004cfd0ef0cd2abd0e7bd3588')]
    rows = first + [(PRODUCER,HERE+'installation.py','c19b20325e177cc27f5d18b14091d72db56a34dd'),
        (BASELINE if script == 'cache_framing.py' else READER,BRIDGE+'installation.py','acf3529cd917c72879995d9fe8833c22206d101e'),
        (READER,BRIDGE+'integrity.py','ed923f92c103f19643a0d3a0dd351e00a614a499'),
        (READER,BRIDGE+'check.py','b2fd7ff420257aaaebe1c5de85872fa0126225d2'),
        (SOURCE,'surface/tests/cross_layer/processes.py','6a8a693b9d90d5a8fbe707e29c2d25c9edad997c')]
    expected = []
    for pin, path, identity in rows:
        raw = (directory/'used-source'/pin/path).read_bytes(); s.same(s.blob(raw), identity, 'special helper source changed')
        expected.append(dict(git=pin,path=path,blob=identity,bytes=len(raw)))
    s.same(report['helpers'], expected, 'special helper inventory changed')


def _common(directory, mode, script, status, s):
    report = s.read(directory/'report.json'); base = s.run_base(directory, report, mode)
    s.same([report['status'],report['source_revision'],report['first_failure']], [status,SOURCE,None], 'special run did not pass')
    _helpers(directory, report, script, s)
    packet = s.read(directory/'cases.json'); oracle, bridge = s.oracles(directory)
    client = ('\n'.join(oracle['fixtures']['client.vive'])+'\n').encode(); s.same(len(oracle['fixtures']['client.vive']),53,'special Source53 changed')
    provider = (directory/'provider.vive').read_bytes(); s.same(s.blob(provider),'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614','special actual Reader provider changed')
    native = base.parent.parent.parent/'.local/object-model-research/captured-query-real-normal-01/inputs'
    s.same(report['historical_inputs'], dict(artifact=str(native/'declarations.elf'), build_record=str(native/'build-record.json'), **packet['literal_inputs']['artifact']), 'special historical-input header changed')
    argv = report['argv']; repo = base.parent.parent.parent
    wanted = [str(repo/HERE/script), *(['run'] if script == 'faults.py' else []), '--source-revision', SOURCE,
        '--artifact', str(native/'declarations.elf'), '--build-record', str(native/'build-record.json'),
        '--output', argv[argv.index('--output')+1]]
    if script == 'faults.py':
        s.need(argv.count('--test-approval') == 1, 'missing special external approval argument')
        offered = PurePosixPath(argv[argv.index('--test-approval')+1])
        s.need(offered.is_absolute() and '..' not in offered.parts and not offered.is_relative_to(base), 'test approval was self-offered')
        wanted += ['--test-approval', str(offered)]
    s.same(argv, wanted, 'special receiver command changed')
    return report, base, packet, oracle, bridge, client, provider


def _old_capture(directory, new_approval, s):
    """Fixed new approval plus three old compiler objects and old policy fix A."""
    rows = deepcopy(new_approval['members']); old = {'surface.compiler.'+short:(identity,size) for short,identity,size in OLD_MEMBERS}
    for row in rows:
        if row['module'].startswith('surface.compiler'):
            row['git'] = COMPILER_A
            if row['module'] in old: row['blob'], row['bytes'] = old[row['module']]
        if row['module'] == POLICY:
            row.update(git=BASELINE, physical=BRIDGE+'profile_data.py', blob=OLD_POLICY, bytes=4251)
    profile = dict(schema='vive-captured-profile/1', namespaces=['surface','surface.tools'], entrypoint=WORKER,
        members=[dict(module=r['module'],path=r['logical'],package=r['package'],blob=r['blob']) for r in rows])
    s.same(s.blob(s.canonical(profile,ascii=True)), OLD_INSTALLATION, 'old fixed approval map changed')
    s.same(s.read(directory/'profile.json'), profile, 'old offered profile self-approved')
    members = [{k:r[k] for k in ('module','physical','logical','git','blob')} for r in rows]
    manifest = dict(installation=OLD_INSTALLATION, producing_revision=BASELINE,
        bootstrap_blob='ba1ca5fe1d561ee85f720184e3cc8fb20169b805', members=members)
    s.same(s.read(directory/'manifest.json'), manifest, 'old frozen manifest changed')
    s.same(s.blob((directory/'compiler-inventory.json').read_bytes()), '8ebdf0cc1fca5da71a34ad692703427409b7dd29', 'old inventory changed')
    bundle = s.read(directory/'bundle.json'); s.same(sorted(bundle), ['members','schema'], 'old bundle fields changed'); s.same(bundle['schema'],'vive-captured-bundle/1','old bundle schema changed')
    s.same([r['module'] for r in bundle['members']], [r['module'] for r in rows], 'old bundle member inventory changed')
    for offered, approved in zip(bundle['members'], rows):
        s.same(sorted(offered), ['module','source_b64'], 'old member fields changed')
        raw = base64.b64decode(offered['source_b64'],validate=True); s.same([s.blob(raw),len(raw)], [approved['blob'],approved['bytes']], 'old source differs from fixed object')
    s.same(s.blob((directory/'captured_loader.py').read_bytes()),manifest['bootstrap_blob'],'old bootstrap changed')
    capture = dict(installation=OLD_INSTALLATION,member_count=38,compiler_revision=COMPILER_A,
        source_bytes=sum(r['bytes'] for r in rows),objects=sorted([[r['module'],r['blob']] for r in rows]))
    s.same(capture['source_bytes'],368535,'historical direct source inventory changed')
    return manifest, capture


def _cache_actor(directory, row, mode, base, installation, identity, members, s, ordinary=False, overflow=False):
    label = row['label']; actor_dir = directory/'actors'/label
    post = ['validated','classification'] + (['checked_queries_worker_reported'] if not ordinary and not overflow else [])
    required = ['label','argv','cwd','environment','outcome','returncode','stdout_bytes','stderr_bytes',*post]
    s.same(sorted(row), sorted(required), 'cache actor/report fields changed')
    s.same(s.read(actor_dir/'process.json'), {k:v for k,v in row.items() if k not in post}, 'cache process/report mismatch')
    s.same([row['outcome'],row['validated'],row['environment'],row['cwd']], ['completed',True,dict(LC_ALL='C',TZ='UTC'),str(base/'checkout')], 'cache actor did not complete in poisoned checkout')
    stdout, stderr = ((actor_dir/name).read_bytes() for name in ('stdout.bin','stderr.bin'))
    s.same([row['stdout_bytes'],row['stderr_bytes']], [len(stdout),len(stderr)], 'cache stream lengths changed'); s.same(stderr,b'','cache stderr changed')
    python = str(base.parent.parent.parent/'.venv/bin/python'); startup = [python,'-I','-S','-B',*(['-O'] if mode else [])]
    if ordinary:
        command = 'import sys; sys.path.insert(0, '+repr(str(base/'checkout'))+'); from surface.compiler.model import STAMP; print(STAMP)'
        s.same(row['argv'],startup+['-c',command],'ordinary stale-cache command changed'); s.same(row['returncode'],0,'ordinary import failed'); s.same(stdout,b'ordinary-B\n','ordinary import did not read stale B')
        s.same(row['classification'],'ordinary actual-model import sentinel; not full compiler checking','ordinary scope changed'); return None
    s.same(row['argv'], startup+[str(base/installation/'captured_loader.py'),str(base/installation/'profile.json'),str(base/installation/'bundle.json'),str(base/(label+'-request.json'))], 'cache captured command changed')
    s.need(stdout.endswith(b'\n') and stdout.count(b'\n')==1 and len(stdout)<=16384,'cache complete frame changed')
    reply = s.read(actor_dir/'stdout.bin')
    if overflow:
        s.same([row['returncode'],len(stdout),reply],[2,52,dict(status='unavailable',reason='reply-budget')],'long framing was partial/wrong refusal')
        s.same(row['classification'],'actual outer framing refusal','long refusal classification changed'); return None
    s.same(row['returncode'],0,'cache positive outer refusal'); s.same(sorted(reply),sorted(['status','installation','runtime','configured_members','loaded_members','result']),'cache outer schema changed')
    s.same([reply['status'],reply['installation'],reply['configured_members']],['ok',identity,38],'cache installation changed'); s.same(reply['runtime'],_runtime(mode),'cache runtime changed'); _loaded(reply,members,s)
    s.same([row['classification'],row['checked_queries_worker_reported']],['captured positive',2],'cache positive count/authority changed')
    return reply['result']


def _cache(directory, mode, s):
    report,base,packet,oracle,bridge,client,provider = _common(directory,mode,'cache_framing.py','passed-installed-refresh-PYC01-and-complete-framing',s)
    s.same([report['old_installation_revision'],report['reader_revision'],report['actual_actor_count'],report['captured_positive_responses'],report['checked_queries_worker_reported'],report['no_native_outputs']], [BASELINE,READER,5,3,6,True], 'cache scope/count header changed')
    s.same(report['limits'],'PYC01 and actual complete-reply framing only. No primary33/FIFO/member faults/build/provider operations/client runtime, new public authority, global deadline or token/native theorem.','cache claims uncovered authority')
    labels = ['ordinary-cache-B','installed-A-A11','installed-B-A11','framing-short-A04','framing-long-A04']
    s.same(report['plan'],labels,'cache plan changed'); s.same([r['label'] for r in report['actors']],labels,'cache actor inventory changed')
    approval,sources = s.approved(directory/'new/installation'); old_manifest,old_capture = _old_capture(directory/'old/installation',approval,s)
    new_manifest = s.read(directory/'new/installation/manifest.json')
    for key,sub,manifest in [('A','old',old_manifest),('B','new',new_manifest)]:
        installation = directory/sub/'installation'
        s.same(report['installation_'+key],dict(manifest=manifest,profile_blob=s.blob((installation/'profile.json').read_bytes()),bundle_blob=s.blob((installation/'bundle.json').read_bytes())),'capture/report identity changed')
    s.same((directory/'old-inventory.json').read_bytes(),(directory/'old/installation/compiler-inventory.json').read_bytes(),'duplicate old inventory changed')
    model = sources['surface.compiler.model']; source_a,source_b = model+b"STAMP = 'ordinary-A'\n",model+b"STAMP = 'ordinary-B'\n"
    s.same((directory/'cache-source-A.py.txt').read_bytes(),source_a,'actual model A body/suffix changed'); s.same((directory/'cache-source-B.py.txt').read_bytes(),source_b,'actual model B body/suffix changed')
    cache_rel = 'surface/compiler/__pycache__/model.cpython-312'+('.opt-1' if mode else '')+'.pyc'
    compiler = [r for r in approval['members'] if r['module'].startswith('surface.compiler')]; s.same(len(compiler),34,'cache did not copy full compiler')
    wanted = {r['logical'] for r in compiler}|{cache_rel}; found = set()
    for path in (directory/'checkout').rglob('*'):
        info=path.lstat(); s.need(not path.is_symlink() and (stat.S_ISREG(info.st_mode) or stat.S_ISDIR(info.st_mode)), 'cache tree has redirected/nonregular input')
        if stat.S_ISREG(info.st_mode): found.add(path.relative_to(directory/'checkout').as_posix())
    s.same(sorted(found),sorted(wanted),'cache namespace/member/cache inventory changed')
    for row in compiler:
        raw=(directory/'checkout'/row['logical']).read_bytes(); s.same(raw,source_a if row['module']=='surface.compiler.model' else sources[row['module']],'checkout member or model base changed')
    pyc=(directory/'checkout'/cache_rel).read_bytes(); s.same([s.blob(pyc),len(pyc)],list(PYC[mode]),'retained actual pyc changed'); s.same(pyc[:16],bytes.fromhex('cb0d0d0a010000007f952e143fd67501'),'unchecked-hash/mode fixture header changed')
    s.same(report['cache_recipe'],dict(source=str(base/'checkout/surface/compiler/model.py'),cache=str(base/'checkout'/cache_rel),optimize=mode,invalidation='UNCHECKED_HASH',outcome='completed',
        source_blob=s.blob(source_a),stale_compiled_source_blob=s.blob(source_b),original_model_blob=s.blob(model),compiler_members=34,pyc_blob=PYC[mode][0],pyc_bytes=PYC[mode][1]),'cache recipe/body/header evidence changed')
    states={r['id']:r for r in bridge['source_oracle']['expected_states']}; short=base/'short/client.vive'; long=base/'long'
    for index in range(9): long /= 'segment'+str(index)+'x'*140
    long /= 'client.vive'
    s.same(report['framing_paths'],dict(short=str(short),long=str(long),short_utf8_bytes=len(str(short).encode()),long_utf8_bytes=len(str(long).encode()),source_blob=s.blob(client),selection=_selection(oracle,states['A04']['select']),limits_override=None),'framing source/selection/path recipe changed')
    members={r['module'] for r in approval['members']}
    for index,row in enumerate(report['actors']):
        old=index==1; ordinary=index==0; overflow=index==4; selected_source=base/'pyc-client/client.vive' if index in (1,2) else short if index==3 else long
        result=_cache_actor(directory,row,mode,base,'old/installation' if old else 'new/installation',OLD_INSTALLATION if old else INSTALLATION,members,s,ordinary,overflow)
        if ordinary: continue
        state=states['A11' if index in (1,2) else 'A04']; request=s.read(directory/(row['label']+'-request.json'))
        s.same(request,_request(base,selected_source,_selection(oracle,state['select'])),'cache/framing offered request changed')
        relative=selected_source.relative_to(base); s.same((directory/relative).read_bytes(),client,'cache/framing Source changed')
        if overflow: continue
        if old:
            dependencies=s.descriptor(request,approval,client,provider); dependencies['capture']=old_capture
            s.same(result,dict(status='collected-internal-captured-bridge',facts=s.facts(oracle,state,request['source']),dependencies=dependencies,query_admission='checked-provider-observations',core_admission='not-run',public_basis=False),'full original installed-A facts/dependencies changed')
        else: s.success(result,request,oracle,state,approval,client,provider)
    return dict(run=directory.name,cache_import_actors=1,captured_A11=2,short_A04=1,long_outer_refusals=1,scope='PYC01/full framing only; six checked queries are worker-reported')


def _ap(directory,mode,s):
    report,base,packet,oracle,bridge,client,provider = _common(directory,mode,'faults.py','passed-installed-refresh-AP01-AP02-AP03-with-A11-baseline',s)
    s.same([report['io_helpers_revision'],report['worker_actors'],report['external_comparisons'],report['timeout_accepted'],report['native_application_outputs']],['7326903ae22efde737730e3f5a68f86f0c504d96',5,1,False,False],'AP count/scope header changed')
    s.same(report['scope'],'AP01/AP02/AP03 only; five workers plus one external comparison. No pyc/framing or new positive cohort.','AP claims uncovered controls')
    s.same(report['limits'],'Trusted bootstrap/Python/stdlib/filesystem and explicit test transformations; historical Core build assertion, no fresh build, public basis, client Core admission or native runtime claim.','AP claims new authority')
    s.same(report['query_count'],'Baseline reports two checked queries; AP03 completion marker proves late boundary. No independent inner-process counter; AP01 before-query attribution is reviewed worker source order.','AP query attribution changed')
    labels=['A11-baseline','AP01-modules','AP01-count_iteration','AP01-failure_scopes','AP03-late-module-loader']
    s.same(report['plan'],labels,'AP plan changed'); s.same([r['label'] for r in report['actors']],labels,'AP actor inventory changed'); s.same((directory/'client.vive').read_bytes(),client,'AP Source changed')
    approval,sources=s.approved(directory/'installation'); profile=s.read(directory/'installation/profile.json'); bundle=s.read(directory/'installation/bundle.json'); rows={r['module']:r for r in approval['members']}
    s.same(report['production'],s.read(directory/'installation/manifest.json'),'AP production header changed')
    files={p.name:dict(blob=s.blob(p.read_bytes()),bytes=p.stat().st_size) for p in (directory/'installation').iterdir()}
    s.same(sorted(files),sorted(['approval.json','bundle.json','captured_loader.py','manifest.json','profile.json']),'AP production file inventory changed'); s.same(report['production_files'],files,'AP raw production identities changed')
    variants=[]; replacements={}; variant_sources={}
    def add(label,changes,transformation):
        offered=deepcopy(profile); substitutions=[]
        for name,raw,origin in changes:
            actual=dict(module=name,blob=s.blob(raw),bytes=len(raw),source='variants/'+label+'/'+name.rsplit('.',1)[-1]+'.py')
            s.same((directory/actual['source']).read_bytes(),raw,'AP raw changed source differs'); next(r for r in offered['members'] if r['module']==name)['blob']=actual['blob']
            substitutions.append(dict(base_origin=rows[name],replacement_origin=origin,actual=actual)); replacements[(label,name)]=raw
        variants.append(dict(id=label,substitutions=substitutions,profile=offered,installation=s.blob(s.canonical(offered,ascii=True)),transformation=transformation))
    for short,identity,size in OLD_MEMBERS:
        name='surface.compiler.'+short; path='surface/compiler/'+short+'.py'; raw=(directory/'variants'/('AP01-'+short)/(short+'.py')).read_bytes()
        s.same([s.blob(raw),len(raw)],[identity,size],'AP old member not fixed historical object'); variant_sources[name]=raw
        add('AP01-'+short,[(name,raw,dict(git=COMPILER_A,path=path,blob=identity,bytes=size))],'Only this compiler member is old; fixed new policy and other37 members are unchanged.')
    old_modules=variant_sources['surface.compiler.modules']; policy=sources[POLICY]; needle=rows['surface.compiler.modules']['blob'].encode(); s.same(policy.count(needle),1,'AP policy waiver boundary ambiguous')
    waived=policy.replace(needle,s.blob(old_modules).encode(),1)
    add('AP02-policy-self-approval',[
        ('surface.compiler.modules',old_modules,dict(git=COMPILER_A,path='surface/compiler/modules.py',blob=s.blob(old_modules),bytes=len(old_modules))),
        (POLICY,waived,dict(kind='trusted-test-transformation',base_blob='652994a34ccfc0418ad14597cd3e68e6591f5fc0'))],
        'Replace only fixed policy modules approval with old modules blob. Fixed external production authority remains unchanged; compare only, never encode or launch this offered installation.')
    marker=base/'AP03-hook.json'; insertion=("            source_modules.__loader__ = object()\n"+"            Path("+repr(str(marker))+").write_text('before-second-decode-loader-mutated\\n', encoding='utf-8')\n").encode()
    s.same((directory/'AP03-insertion.py.txt').read_bytes(),insertion,'AP03 hook is not exact causal insertion'); s.same(sources[WORKER].count(BOUNDARY.encode()),1,'AP03 boundary not unique')
    worker=sources[WORKER].replace(BOUNDARY.encode(),insertion+BOUNDARY.encode(),1); s.same(s.blob(worker),AP_WORKERS[mode],'AP03 fixed worker bytes changed')
    add('AP03-late-module-loader',[(WORKER,worker,dict(kind='trusted-test-transformation',base_blob='1dc13e068d04025d73474296b9f4ab03b3068e45'))],dict(boundary=BOUNDARY,insertion_blob=s.blob(insertion),marker=str(marker),action='Set source_modules.__loader__ to object() only, then record completed hook outside reply.'))
    proposal=dict(schema='vive-installed-refresh-approval-tests/1',source_revision=SOURCE,python_optimize=mode,contract_git=CONTRACT,producer_git=PRODUCER,
        production_approval_git=APPROVAL,production_approval_blob=APPROVAL_BLOB,production_installation=INSTALLATION,production_files=files,variants=variants,
        authority='Root approval for these exact test transformations/comparison only; not production approval or client authority')
    s.same(s.read(directory/'proposed-test-approval.json'),proposal,'AP proposal waived/omitted fixed authority'); s.same(s.read(directory/'external-test-approval.json'),proposal,'AP external approval differs')
    external_blob=s.blob((directory/'external-test-approval.json').read_bytes())
    s.same(report['test_variants'],dict(approval_blob=external_blob,variants=variants,origin_rule='Changed worker/policy bytes have transformed test origin, not the base Git object identity.'),'AP approved transformation header changed')
    prepared=s.read(directory/'prepare.json')
    s.same([prepared['status'],prepared['source_revision'],prepared['python_optimize'],prepared['first_failure'],prepared['actors'],prepared['comparisons'],prepared['fault_bundles_encoded'],prepared['worker_actors'],prepared['queries']],['prepared-awaiting-external-test-approval',SOURCE,mode,None,[],[],False,0,0],'AP preparation claimed execution/bundle too early')
    s.same(prepared['proposed_test'],proposal,'AP prepared approval changed'); s.same(prepared['production'],report['production'],'AP production changed between phases'); s.same(prepared['helpers'],report['helpers'],'AP helpers changed between phases')
    for item in variants:
        label=item['id']; folder=directory/'variants'/label
        expected_files={change['actual']['source'].rsplit('/',1)[-1] for change in item['substitutions']}
        if label!='AP02-policy-self-approval':
            expected_files|={'profile.json','bundle.json'}; offered=deepcopy(bundle)
            for change in item['substitutions']:
                name=change['actual']['module']; next(r for r in offered['members'] if r['module']==name)['source_b64']=base64.b64encode(replacements[(label,name)]).decode()
            s.same(s.read(folder/'profile.json'),item['profile'],'AP offered profile changed more than approved member(s)'); s.same(s.read(folder/'bundle.json'),offered,'AP full bundle differs from exact approved substitutions')
        else: s.need(not (directory/label).exists(),'AP02 has an actor/launch directory')
        s.same(sorted(p.name for p in folder.iterdir()),sorted(expected_files),'AP variant inventory contains unexpected bundle/launch/product')
    ap02=next(r for r in variants if r['id']=='AP02-policy-self-approval')
    s.same(report['comparisons'],[dict(id=ap02['id'],phase='fixed-production-external-comparison',outcome='rejected',offered_installation=ap02['installation'],worker_launched=False,bundle_encoded=False,reason='external-member-approval',validated=True)],'AP02 self-approval was not fixed-authority comparison only')
    s.same((directory/'AP03-hook.json').read_bytes(),MARKER,'AP03 causal completion marker missing/changed')
    s.same(report['completed_hook'],dict(path=str(marker),blob=s.blob(MARKER),boundary=BOUNDARY),'AP03 causal marker header changed')
    state=next(r for r in bridge['source_oracle']['expected_states'] if r['id']=='A11'); expected_request=_request(base,base/'client.vive',_selection(oracle,state['select'])); members=set(sources)
    for index,row in enumerate(report['actors']):
        item=None if index==0 else next(r for r in variants if r['id']==row['label']); identity=INSTALLATION if item is None else item['installation']
        result,request=s.actor(directory/row['label'],row,mode,base,identity=identity,variant=None if item is None else 'variants/'+item['id'])
        s.same([row['cwd'],row['installation']],[str(base.parent.parent.parent),identity],'AP actor cwd/installation attribution changed'); _loaded(s.read(directory/row['label']/'stdout.bin'),members,s)
        s.same(request,expected_request,'AP cause used a different Source/provider/selection/input')
        if index==0: s.success(result,request,oracle,state,approval,client,provider)
        else: s.same(result,dict(status='unavailable',reason='captured-module-identity' if index==4 else 'captured-member-approval',core_admission='not-run'),'AP wrong cause/partial facts/false authority')
    return dict(run=directory.name,AP_worker_requests=5,external_comparisons=1,scope='AP01/AP02/AP03 with original A11 baseline only; no additional pending control passes')


def audit_special(root, shared):
    """Return four checked saved-run summaries; caller owns the final audit report."""
    results=[]
    for name,mode in [('normal',0),('optimized',1)]:
        results.append(_cache(root/'runs'/('cache-framing-'+name+'-01'),mode,shared))
        results.append(_ap(root/'runs'/('ap-'+name+'-01'),mode,shared))
    return results
