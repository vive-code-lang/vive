"""Offline installed-refresh receipt audit; no compiler, worker or native execution.

The downloaded corpus uses runs/<original run name>. This reader reconstructs
literal facts and complete dependencies without following historical live paths.
The companion reader covers the separately frozen cache/framing and approval gates.
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
from types import SimpleNamespace

HERE = 'surface/tests/context/installed-refresh/'
CONTRACT = 'a36bd7337cf504500730355e71ad0d234a2e6f88'
APPROVAL_BLOB = '36d4de171d281f3aa4d15aff77971b02d1aaf53a'
INSTALLATION = 'a57801d2cec8831db44bc567f965162e8f57142f'
COMPILER = '79efa1e62c6565ee73287b276a642b760d650aec'
CASES_BLOB = '8725967e89ee80fc9a99d1a3d7c607a89fbcd173'
SOURCE_ORACLE = '3857e3ecd3d5bc88ff81efbd748c2cdad16d137f'
BRIDGE_ORACLE = 'e0f8d610117d526a49d9c3de3578bb6c981810fb'
PRIMARY = '6494e23db72c2f7cc274e724eb6345403727a23a'
FIFO = '7326903ae22efde737730e3f5a68f86f0c504d96'
KINDS = dict(zip(('open-err', 'open-ok', 'count-preheader', 'shadow-continue',
    'read-err-retained', 'read-ok-retained', 'close-ok-consumed', 'close-err-consumed',
    'idle-while-continue', 'idle-return', 'relay-return'),
    ('return', 'bind', 'for', 'continue', 'match', 'assign', 'return', 'return',
     'continue', 'return', 'return')))


def need(value, message):
    if not value: raise ValueError(message)


def canonical(value, ascii=False):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=ascii, allow_nan=False).encode()


def same(actual, expected, message):
    if type(actual) is bytes or type(expected) is bytes:
        need(type(actual) is bytes and type(expected) is bytes and actual == expected, message)
    else: need(canonical(actual) == canonical(expected), message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def read(path):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key'); result[key] = value
        return result
    def refuse(_): raise ValueError('outside finite integer JSON profile')
    return json.loads(path.read_bytes(), object_pairs_hook=pairs,
                      parse_float=refuse, parse_constant=refuse)


def approved(directory):
    raw = (directory/'approval.json').read_bytes()
    same(blob(raw), APPROVAL_BLOB, 'external approval changed')
    approval = read(directory/'approval.json')
    profile = dict(schema='vive-captured-profile/1', namespaces=['surface', 'surface.tools'],
        entrypoint='surface.tools.worker', members=[dict(module=r['module'], path=r['logical'],
        package=r['package'], blob=r['blob']) for r in approval['members']])
    same(read(directory/'profile.json'), profile, 'offered profile not externally approved')
    same(blob(canonical(profile, ascii=True)), INSTALLATION, 'wrong installation identity')
    bundle = read(directory/'bundle.json')
    same(sorted(bundle), ['members', 'schema'], 'bundle keys changed')
    same(bundle['schema'], 'vive-captured-bundle/1', 'bundle schema changed')
    same([r['module'] for r in bundle['members']], [r['module'] for r in approval['members']], 'bundle inventory changed')
    sources = {}
    for row, expected in zip(bundle['members'], approval['members']):
        same(sorted(row), ['module', 'source_b64'], 'bundle member keys changed')
        raw = base64.b64decode(row['source_b64'], validate=True)
        same([blob(raw), len(raw)], [expected['blob'], expected['bytes']], 'captured member changed')
        sources[row['module']] = raw
    same([len(sources), sum(map(len, sources.values()))], [38, 369899], 'capture inventory changed')
    same(blob((directory/'captured_loader.py').read_bytes()), approval['bootstrap']['blob'], 'bootstrap changed')
    same(read(directory/'manifest.json'), dict(profile_name=approval['profile_name'], installation=INSTALLATION,
        approval_git='63601a853ed65ed45521d780369a0ae8f788be77', approval_path=HERE+'approval.json',
        approval_blob=APPROVAL_BLOB, compiler_revision=COMPILER, bootstrap_blob=approval['bootstrap']['blob'],
        member_count=38, source_bytes=369899, members=approval['members']), 'capture manifest changed')
    return approval, sources


def oracles(directory):
    for name, expected in [('source', SOURCE_ORACLE), ('bridge', BRIDGE_ORACLE)]:
        same(blob((directory/(name+'-oracle.json')).read_bytes()), expected, 'literal oracle changed')
    return read(directory/'source-oracle.json'), read(directory/'bridge-oracle.json')


def selection(oracle, name):
    row = oracle['selections'][name]; fn = oracle['functions'][row['function']]
    return dict(function=fn['ordinal'], function_span=fn['name_span'],
                statement=row['statement'], head_span=row['head_span'])


def facts(oracle, state, source):
    # Same independently frozen eleven-state construction as e530's receiver;
    # no observed facts or compiler output supplies an expected binding/site.
    def function(name):
        row = oracle['functions'][name]
        return dict(file=source, ordinal=row['ordinal'], name_span=row['name_span'], name=name)
    def binding(name):
        row = oracle['bindings'][name]
        return dict(function=function(row['function']), ordinal=row['ordinal'], name_span=row['span'],
            name=row['name'], type=row['type'], mode='edit' if row.get('role') == 'edit-input' else None)
    selected = oracle['selections'][state['select']]
    expected = dict(status='collected-internal', site=dict(function=function(selected['function']),
        ordinal=selected['statement'], head_span=selected['head_span'], kind=KINDS[state['select']]),
        live=[binding(k) for k in state['live']],
        function_return_requires=[binding(k) for k in state['function_return_requires']],
        name_resolution={k: binding(v) for k,v in state.get('name_resolution', {}).items()},
        trap_duty=[dict(item, owner=binding(item['owner'])) for item in state['trap_duty']], loop=None,
        return_contract={'Result': ['Total', 'Code']}, domains=dict(Code=[0,63], Total=[0,255]),
        core_admission='not-run', boundary='Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.')
    labels = [*state['live'], *state['function_return_requires']]
    if state['loop'] is not None:
        loop = oracle['loops'][state['loop']]
        expected['loop'] = dict(site=dict(function=function(loop['function']), ordinal=loop['statement'],
            head_span=loop['head_span'], kind=loop['kind']), kind=loop['kind'],
            entry_requires=[binding(k) for k in loop['entry_requires']])
        labels += loop['entry_requires']
        if loop['kind'] == 'for': expected['domains']['Count'] = [0,3]
    labels += list(state.get('name_resolution', {}).values())
    expected['bindings'] = [binding(k) for k in dict.fromkeys(labels)]
    return expected


def interface(retained):
    owner = dict(kind='nominal', name='Reader', arguments=[])
    def procedure(name, masks):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=[
            dict(name='resource', ty=owner, entry=masks[0], ok=masks[1], err=masks[2], loanFrom=None),
            dict(name='data', ty=dict(kind='word'), entry=False, ok=True, err=True, loanFrom=None)])
    rows = [procedure('open_reader', (False,True,False)), procedure('read_reader', (True,True,True)),
            procedure('close_reader', (True,False,False))]
    if retained: rows.append(procedure('refuse_close_reader', (True,False,True)))
    return dict(procedures=rows, nominals=[dict(name='Reader', params=[], resource=True,
        hostOwned=False, constructible=False, anchor=None, fields=[])])


def descriptor(request, approval, source, provider, retained=False):
    def file(path, raw, **extra): return dict(canonical=path, bytes=len(raw), blob=blob(raw), **extra)
    encoded = canonical(interface(retained))
    return dict(kind='internal-captured-bridge-dependencies/1', public_revision=False,
        capture=dict(installation=INSTALLATION, member_count=38, compiler_revision=COMPILER,
            source_bytes=369899, objects=sorted([[r['module'],r['blob']] for r in approval['members']])),
        source=dict(requested=request['source'], canonical_entry=request['source'],
            files=[file(request['source'], source, logical=request['source'])]),
        provider=dict(requested=request['provider'], canonical_entry=request['provider'],
            files=[file(request['provider'], provider)], interface_blob=blob(encoded), interface_bytes=len(encoded)),
        query=dict(artifact_blob='720751b17e2af30bb204c480952f007eec9962aa', artifact_bytes=37839408,
            build_record_blob='94f750fb6cdd88930206e962e282fb6b2fd83474',
            historical_build='540c6c0c66f4e9baa93104aa3425f636ea90939b',
            historical_Core_tree='babafb062254710ec3592f853e8a8a4b1271777b', checked_queries=2,
            requested_artifact=request['artifact'], requested_build_record=request['build_record'],
            authority='captured profile literals; same sealed read-only FD for both queries'),
        selection=request['selection'], source_profile='readonly-bytes',
        source_graph_limits=dict(modules=32, bytes=262144, depth=16, per_file_bytes=65536),
        limits={**dict(max_bindings=32,max_walk_entries=8192,provider_files=128,provider_bytes=4194304,
            query_stdout=33554432,query_stderr=65536,query_seconds=120), **request.get('limits', {})},
        anchor=str(PurePosixPath(request['source']).parent),
        trust='Separate trusted loader/bootstrap, Python/stdlib, kernel exec/seals, dynamic runtime and source filesystem; '
              'historical build assertion is not source equivalence; no public basis or runtime/native theorem')


def actor(directory, row, mode, base, identity=INSTALLATION, variant=None):
    process = read(directory/'process.json')
    # Receiver adds validated after writing process.json; it is a report field.
    same(process, {k:v for k,v in row.items() if k != 'validated'}, 'process/report mismatch')
    same([row['outcome'],row['returncode'],row['environment']], ['completed',0,dict(LC_ALL='C',TZ='UTC')], 'process did not complete')
    same(row.get('validated'), True, 'actor not validated')
    stdout = (directory/'stdout.bin').read_bytes()
    same(row['stdout_bytes'], len(stdout), 'stdout length changed')
    same((directory/'stderr.bin').read_bytes(), b'', 'worker stderr')
    need(stdout.endswith(b'\n') and stdout.count(b'\n') == 1 and len(stdout) <= 16384, 'bad reply frame')
    reply = read(directory/'stdout.bin')
    same(sorted(reply), sorted(['status','installation','runtime','configured_members','loaded_members','result']), 'outer reply shape changed')
    same([reply['status'],reply['installation'],reply['configured_members']], ['ok',identity,38], 'outer identity changed')
    if 'installation' in row: same(row['installation'],identity,'process installation changed')
    runtime = reply['runtime']
    # Exact recorded host, not a portable claim about other Python versions.
    same(runtime, dict(implementation='cpython', version=[3,12,7], isolated=1, no_site=1,
        dont_write_bytecode=1, optimize=mode, filesystem_encoding='utf-8', xoptions={}, warnoptions=[],
        import_paths=['/usr/lib/python312.zip','/usr/lib/python3.12','/usr/lib/python3.12/lib-dynload'],
        flags=dict(bytes_warning=0,debug=0,dev_mode=False,dont_write_bytecode=1,hash_randomization=1,
            ignore_environment=1,inspect=0,int_max_str_digits=4300,interactive=0,isolated=1,n_fields=18,
            n_sequence_fields=18,n_unnamed_fields=0,no_site=1,no_user_site=1,optimize=mode,quiet=0,
            safe_path=True,utf8_mode=1,verbose=0,warn_default_encoding=0)), 'complete recorded runtime changed')
    loaded = reply['loaded_members']; need(type(loaded) is list and all(type(n) is str for n in loaded), 'bad loaded inventory')
    same(loaded, sorted(set(loaded)), 'duplicate/reordered loaded inventory')
    mandatory = {'surface.tools.worker','surface.tools.profile_data','surface.tools.checked_snapshot',
        'surface.tools.sealed_query','surface.compiler.modules','surface.compiler.authored_sites',
        'surface.compiler.core_calls','surface.compiler.custody_facts','surface.compiler.model','surface.compiler.profiles'}
    need(mandatory <= set(loaded),'mandatory worker imports missing')
    argv = row['argv']; need(type(argv[0]) is str and PurePosixPath(argv[0]).is_absolute(), 'Python path changed')
    selected = base/(variant or 'installation')
    same(argv[1:], ['-I','-S','-B',*(['-O'] if mode else []), str(base/'installation/captured_loader.py'),
        str(selected/'profile.json'),str(selected/'bundle.json'),str(base/row['label']/'request.json')], 'worker command changed')
    request = read(directory/'request.json')
    return reply['result'], request


def run_base(directory, report, mode):
    same(report['contract_revision'], CONTRACT, 'contract revision changed')
    same(blob((directory/'cases.json').read_bytes()),CASES_BLOB,'frozen scenario packet changed')
    same(report['python_optimize'],mode,'receiver mode changed')
    same(report['producer_revision'],'9d512f819433c0e798ecc391c69c4c21acd275db','producer revision changed')
    same(report['approval_revision'],'63601a853ed65ed45521d780369a0ae8f788be77','approval revision changed')
    argv = report['argv']; need(argv.count('--output') == 1,'output command changed')
    base = PurePosixPath(argv[argv.index('--output')+1])
    if not base.is_absolute():
        cwd=PurePosixPath(report['actors'][0]['cwd'])
        need(cwd.is_absolute() and '..' not in base.parts,'invalid historical relative output')
        same(str(base.parent),'.local/object-model-research','unexpected relative output root')
        base=cwd/base
    same(base.name,'installed-refresh-'+directory.name,'historical run name changed')
    need(base.is_absolute(),'noncanonical historical output')
    same(blob((directory/'build-record.json').read_bytes()),'94f750fb6cdd88930206e962e282fb6b2fd83474','historical build assertion changed')
    return base


def receiver_sources(directory,report,source_revision,script,script_blob):
    old = 'e53031890cf3d1091eb92e395b5bd0a898a0a84b'
    bridge = 'surface/tests/context/captured-bridge/'
    expected = [(source_revision,HERE+script,script_blob),
        ('9d512f819433c0e798ecc391c69c4c21acd275db',HERE+'installation.py','c19b20325e177cc27f5d18b14091d72db56a34dd'),
        (old,bridge+'installation.py','acf3529cd917c72879995d9fe8833c22206d101e'),
        (old,bridge+'integrity.py','ed923f92c103f19643a0d3a0dd351e00a614a499'),
        (old,bridge+'check.py','b2fd7ff420257aaaebe1c5de85872fa0126225d2'),
        (source_revision,'surface/tests/cross_layer/processes.py','6a8a693b9d90d5a8fbe707e29c2d25c9edad997c')]
    observed = []
    for pin,path,identity in expected:
        raw = (directory/'used-source'/pin/path).read_bytes()
        same(blob(raw),identity,'producing/helper source changed')
        observed.append(dict(git=pin,path=path,blob=identity,bytes=len(raw)))
    same(report['helper_objects' if script=='check.py' else 'helpers'],observed,'helper inventory changed')


def expected_request(base,source,provider,selected,extra=None):
    repo = base.parent.parent.parent
    native = repo/'.local/object-model-research/captured-query-real-normal-01/inputs'
    return dict(schema='internal-captured-bridge-request/1',source=str(source),provider=str(provider),
        artifact=str(native/'declarations.elf'),build_record=str(native/'build-record.json'),
        selection=selected,**(extra or {}))


def diagnostic(result,code,source):
    same(sorted(result),['core_admission','diagnostic','status'],'partial Source refusal')
    same([result['status'],result['core_admission']],['source-rejected','not-run'],'wrong Source refusal')
    value = result['diagnostic']
    need(type(value) is dict and {'code','message','line','column'} <= set(value) <=
         {'code','message','line','column','source'},'Diagnostic.record shape changed')
    same(value['code'],code,'diagnostic code changed')
    need(type(value['message']) is str and value['message'] and
         all(type(value[k]) is int and value[k] > 0 for k in ('line','column')),'diagnostic location/message changed')
    if 'source' in value: need(value['source'] in (str(source),PurePosixPath(source).name),'diagnostic Source changed')


def success(result, request, oracle, state, approval, source, provider, retained=False):
    same(result, dict(status='collected-internal-captured-bridge', facts=facts(oracle,state,request['source']),
        dependencies=descriptor(request,approval,source,provider,retained), query_admission='checked-provider-observations',
        core_admission='not-run', public_basis=False), 'complete facts/dependencies/authority changed')


def primary(directory, mode):
    report = read(directory/'report.json'); packet = read(directory/'cases.json')
    base = run_base(directory, report, mode)
    same([report['status'],report['source_revision'],report['first_failure']],
         ['passed-installed-refresh-primary22-and-eleven-ordinary-controls',PRIMARY,None], 'primary did not pass')
    receiver_sources(directory,report,PRIMARY,'check.py','794691ab97ed6778dd387b5af3d543e43e68f1d6')
    same(report['special_controls'],'not-run; FIFO/pyc/member faults/framing remain separate','primary makes false wider claim')
    oracle, bridge = oracles(directory); states = bridge['source_oracle']['expected_states']
    approval, sources = approved(directory/'installation')
    same(report['installation'],read(directory/'installation/manifest.json'),'primary capture receipt changed')
    labels = [kind+'-'+s['id'] for kind in ('ordinary','retained') for s in states]
    labels += [r['id'] for r in packet['source_schema_profile_controls']]
    same([r['label'] for r in report['actors']], labels, 'primary actor inventory changed')
    same(report['plan'],labels,'primary plan changed')
    same([len(labels),report['positive_requests'],report['positive_checked_queries_worker_reported']], [33,22,44], 'primary counts changed')
    literal = ('\n'.join(oracle['fixtures']['client.vive'])+'\n').encode()
    vectors = next(r for r in packet['source_schema_profile_controls'] if r['id']=='R3-profile')
    vector_source = (directory/'vector-candidate.vive').read_bytes()
    same(blob(vector_source),vectors['source_blob'],'vector Source changed')
    vector_provider = (directory/'providers/vector-root.vive').read_bytes()
    same(blob(vector_provider),vectors['provider_blob'],'vector provider changed')
    raw_cases = (directory/'R3-cases.json').read_bytes()
    same(blob(raw_cases),'bff6fac74e6acd9c09f8f74d8770100938b337fd','R3 exclusion packet changed')
    r09 = next(r for r in read(directory/'R3-cases.json')['refused'] if r['id']=='R09-marker-with-explicit-family')
    marker = vector_source.decode()
    for edit in r09['edits']:
        same(marker.count(edit['old']),1,'ambiguous R3 edit'); marker=marker.replace(edit['old'],edit['new'],1)
    marker = (marker+r09['append_function']).encode()
    members = set(sources)
    for index,row in enumerate(report['actors']):
        case = directory/row['label']; result, request = actor(case,row,mode,base)
        same(row['cwd'],str(base.parent.parent.parent),'worker cwd changed')
        reply = read(case/'stdout.bin'); need(set(reply['loaded_members']) <= members, 'unknown loaded member')
        if index < 22:
            kind = 'ordinary' if index < 11 else 'retained'; state = states[index % 11]
            same(row['expected'],dict(status='collected-internal-captured-bridge'),'positive expected category changed')
            same((case/'client.vive').read_bytes(),literal,'positive Source changed')
            same(request['selection'],selection(oracle,state['select']),'selected entry changed')
            same(request['source'],str(base/row['label']/'client.vive'),'Source request path changed')
            same(request['provider'],str(base/'providers'/(kind+'.vive')),'provider request path changed')
            same(request,expected_request(base,base/row['label']/'client.vive',base/'providers'/(kind+'.vive'),selection(oracle,state['select'])),'positive request changed')
            provider = (directory/'providers'/(kind+'.vive')).read_bytes()
            same(blob(provider),packet['literal_inputs'][kind]['blob'],'provider changed')
            success(result,request,oracle,state,approval,literal,provider,kind=='retained')
        else:
            control = packet['source_schema_profile_controls'][index-22]; expected = control['expect']
            text = list(oracle['fixtures']['client.vive']); kind=control.get('provider','ordinary')
            chosen = selection(oracle,states[int(control.get('state','A02')[1:])-1]['select']); extra={}
            if control['id'] in ('R3-profile','R3-R09-raw-marker'):
                raw = vector_source if control['id']=='R3-profile' else marker
                chosen = vectors['selection']; provider_path=base.parent.parent.parent/vectors['provider_path']
            elif control['id']=='G01':
                item=oracle['ambiguous_origin'][0];selected=item['select'];text=[*text[:10],*item['tail_lines']]
                chosen=dict(function=selected['function_ordinal'],function_span=selected['function_name_span'],statement=selected['statement'],head_span=selected['head_span'])
                raw=('\n'.join(text)+'\n').encode();provider_path=base/'providers/ordinary.vive'
            else:
                edit=control.get('source_edit',{})
                if 'insert_before_line' in edit:text.insert(edit['insert_before_line']-1,edit['text'])
                elif 'replace_line' in edit:text[edit['replace_line']-1]=edit['text']
                elif 'replace_all' in edit:text=[line.replace(*edit['replace_all']) for line in text]
                if 'selection' in control:chosen=selection(oracle,control['selection'])
                chosen.update(control.get('selection_override',{}));extra=dict(control.get('request_extra',{}))
                if 'limits' in control:extra['limits']=control['limits']
                raw=('\n'.join(text)+'\n').encode();provider_path=base/'providers'/(kind+'.vive')
            same((case/'client.vive').read_bytes(),raw,'negative Source offer changed')
            same(request,expected_request(base,base/row['label']/'client.vive',provider_path,chosen,extra),'negative request offer changed')
            same(row['expected'],expected,'report expected category changed')
            if expected['status'] == 'source-rejected':
                diagnostic(result,expected['code'],request['source'])
            else: same(result,dict(status='unavailable',reason=expected['reason'],core_admission='not-run'),'wrong refusal/partial result')
    return dict(run=directory.name, primary_requests=33, original_positive_requests=22)


def fifo(directory, mode):
    report = read(directory/'report.json')
    base = run_base(directory,report,mode)
    same([report['status'],report['source_revision'],report['first_failure']],
        ['passed-installed-refresh-IO01-IO02-with-A11-baseline',FIFO,None], 'FIFO gate did not pass')
    receiver_sources(directory,report,FIFO,'io.py','e72541607a612c6004cfd0ef0cd2abd0e7bd3588')
    same([r['label'] for r in report['actors']], ['A11-baseline','IO01-initial-FIFO','IO02-late-FIFO'], 'FIFO actor inventory changed')
    same([report['worker_actors'],report['no_timeout_accepted']], [3,True], 'FIFO count/timeout gate changed')
    oracle, bridge = oracles(directory); approval,sources = approved(directory/'installation')
    same(report['production'],read(directory/'installation/manifest.json'),'FIFO production receipt changed')
    literal = ('\n'.join(oracle['fixtures']['client.vive'])+'\n').encode()
    same((directory/'original-client.vive').read_bytes(),literal,'original late Source changed')
    provider = (directory/'provider.vive').read_bytes(); same(blob(provider),'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614','FIFO provider changed')
    variant = report['test_variant']; proposal = read(directory/'proposed-test-approval.json')
    same(proposal['source_revision'],FIFO,'test approval producing source changed')
    same(proposal['python_optimize'],mode,'test approval mode changed')
    same(proposal['production_approval_blob'],APPROVAL_BLOB,'test waived production approval')
    same(proposal['production_installation'],INSTALLATION,'test approval origin changed')
    same(proposal['source'],str(base/'late-source/client.vive'),'hook Source changed')
    same(proposal['marker'],str(base/'late-source/fifo-hook.json'),'hook marker path changed')
    same(read(directory/'external-test-approval.json'),proposal,'external test approval differs')
    modified = (directory/'test-variant/worker.py').read_bytes()
    same(blob(modified),proposal['test_worker_blob'],'test worker not approved')
    same(blob(modified), ['056513e027f7e8d432c13bdac5fbb08f6241cfdc',
                         'bfe4e053b7a9cef4a767fb92247879793f65a95d'][mode], 'different approved FIFO test worker')
    boundary = "            current = _decode(query, request['provider'], anchor, limits)\n".encode()
    insertion = (directory/'test-variant/insertion.py.txt').read_bytes()
    same(modified,sources['surface.tools.worker'].replace(boundary,insertion+boundary,1),'worker transformation differs')
    same(blob(insertion),proposal['insertion_blob'],'hook approval differs')
    same(blob(modified),variant['worker_blob'],'fault worker receipt differs')
    profile = read(directory/'installation/profile.json')
    bundle = read(directory/'installation/bundle.json')
    next(r for r in profile['members'] if r['module']=='surface.tools.worker')['blob'] = blob(modified)
    next(r for r in bundle['members'] if r['module']=='surface.tools.worker')['source_b64'] = base64.b64encode(modified).decode()
    same(read(directory/'test-variant/profile.json'),profile,'variant profile changed more than approved worker')
    same(read(directory/'test-variant/bundle.json'),bundle,'variant bundle changed more than approved worker')
    same(variant['installation'],blob(canonical(profile,ascii=True)),'variant installation identity changed')
    same(variant,dict(installation=blob(canonical(profile,ascii=True)),worker_blob=blob(modified),
        worker_bytes=len(modified),base_origin=next(r for r in approval['members'] if r['module']=='surface.tools.worker'),
        source='test-variant/worker.py',approval_blob=blob((directory/'external-test-approval.json').read_bytes()),
        classification='approved transformed test bytes; no eff28 Git-origin claim for changed worker'),
        'FIFO changed worker retains false origin or authority')
    marker = read(directory/'late-source/fifo-hook.json')
    same(marker,report['completed_hook'],'completed marker differs')
    same(marker,dict(stage='before-second-decode',kind='FIFO',device=report['late_fifo_after']['device'],inode=report['late_fifo_after']['inode']),'missing causal FIFO hook')
    same([report['initial_fifo_before']['kind'],report['late_fifo_after']['kind']],['FIFO','FIFO'],'wrong file kind')
    for index,row in enumerate(report['actors']):
        result,request = actor(directory/row['label'],row,mode,base,
            variant['installation'] if index == 2 else INSTALLATION,'test-variant' if index == 2 else None)
        need(set(read(directory/row['label']/'stdout.bin')['loaded_members']) <= set(sources),'unknown FIFO loaded member')
        same(row['cwd'],str(base.parent.parent.parent),'FIFO worker cwd changed')
        same(request['source'],str(base/('initial-source' if index == 1 else 'late-source')/'client.vive'),'FIFO source path changed')
        same(request['selection'],selection(oracle,'relay-return'),'FIFO selection changed')
        same(request['provider'],str(base/'provider.vive'),'FIFO provider path changed')
        same(request,expected_request(base,base/('initial-source' if index==1 else 'late-source')/'client.vive',base/'provider.vive',selection(oracle,'relay-return')),'FIFO request changed')
        if index == 0:
            success(result,request,oracle,next(s for s in bridge['source_oracle']['expected_states'] if s['id']=='A11'),approval,literal,provider)
        elif index == 1:
            diagnostic(result,'S_IMPORT',request['source'])
        else: same(result,dict(status='unavailable',reason='source-changed',core_admission='not-run'),'late FIFO wrong cause/partial facts')
    return dict(run=directory.name, fifo_requests=3)


def fifo_inventory(root):
    expected = []
    for mode in ('normal','optimized'):
        run = 'io-'+mode+'-01'; report=read(root/'runs'/run/'report.json')
        for sub,key in [('initial-source','initial_fifo_before'),('late-source','late_fifo_after')]:
            info=report[key]; path='runs/'+run+'/'+sub+'/client.vive'
            need(not (root/path).exists(),'archived FIFO must be identity evidence only')
            need(all(type(info[k]) is int and info[k]>0 for k in ('device','inode')),'FIFO identity invalid')
            same(info['mode'],384,'FIFO permissions changed')
            expected.append(dict(path=path,kind='FIFO',device=info['device'],inode=info['inode'],mode=384,
                archive='identity receipt only; no FIFO opened or extracted'))
    rows=read(root/'special-files.json')
    same(sorted(rows,key=lambda r:r['path']),sorted(expected,key=lambda r:r['path']),'raw FIFO identity inventory changed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,required=True); parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args(); need(not args.output.exists(),'use a fresh audit result')
    root = args.root.resolve(strict=True); results = []
    first = read(root/'runs/primary-normal-01/report.json')
    same([first['status'],first['source_revision'],first['actors'],first['first_failure']],
        ['failed','b636c3c021b61c13c2441b0e6fb563df6986198f',[],
         dict(message='Object of type bytes is not JSON serializable',stage='setup',type='TypeError')], 'first setup failure not preserved')
    for mode,index in [('normal',0),('optimized',1)]:
        results.append(primary(root/'runs'/('primary-'+mode+('-02' if index==0 else '-01')),index))
        results.append(fifo(root/'runs'/('io-'+mode+'-01'),index))
    fifo_inventory(root)
    helper_path=Path(__file__).with_name('special_audit.py')
    namespace=dict(__name__='_installed_refresh_special_audit',__file__=str(helper_path))
    # Execute the companion's actual source, avoiding alternate import/pyc paths.
    # This is trusted audit code, never a captured compiler or worker member.
    exec(compile(helper_path.read_bytes(),str(helper_path),'exec',dont_inherit=True),namespace)
    results.extend(namespace['audit_special'](root,SimpleNamespace(**globals())))
    result = dict(status='passed-offline-installed-refresh-complete-receipt-audit', runs=results,
        execution='No compiler, worker, query or native execution. Checks the saved primary, FIFO, cache/framing and AP gates only; no public basis or native correctness result.')
    args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__': main()
