"""Keep explicit loop controls tied to literal histories and actual processes."""
import json
import re
from ..evidence import custody_checked
from copy import deepcopy
from pathlib import Path

from .controls import MODES, corpus, reference_expected, scope_source


def expand(data):
    if 'format' not in data:
        return deepcopy(data)
    assert data['format'] == 'reader-loop-scope-receipts-v1'
    result = deepcopy(data)
    result.pop('format')
    pools = result.pop('receipt_pools')
    def fetch(name, index):
        assert type(index) is int and 0 <= index < len(pools[name])
        return deepcopy(pools[name][index])
    for row in result['commands']:
        if 'stdout_receipt' in row:
            row['stdout'] = fetch('stdout', row.pop('stdout_receipt'))
    for row in result.get('surface', []):
        for name in ('source', 'report', 'mappings'):
            if name + '_receipt' in row:
                row[name] = fetch(name, row.pop(name + '_receipt'))
    return result


def archive(data):
    """Intern exact repeated fields; never summarize commands or observations."""
    validate(data)
    result = deepcopy(data)
    result['format'] = 'reader-loop-scope-receipts-v1'
    pools = result['receipt_pools'] = {key: [] for key in ('stdout', 'source', 'report', 'mappings')}
    def intern(name, value):
        if value not in pools[name]:
            pools[name].append(value)
        return pools[name].index(value)
    for row in result['commands']:
        if 'stdout' in row:
            row['stdout_receipt'] = intern('stdout', row.pop('stdout'))
    for row in result.get('surface', []):
        for name in ('source', 'report', 'mappings'):
            if name in row:
                row[name + '_receipt'] = intern(name, row.pop(name))
    assert expand(result) == data
    return result


def validate(data):
    data = expand(data)
    assert data['status'] == 'passed' and data['source_dirty'] is False
    assert data['route'] in ('ordinary-explicit-reader-policy-controls-v1', 'internal-retained-reader-loop-scope-v1',
        'internal-shared-reader-loop-scope-v1','normal-retained-reader-loop-scope-v1')
    normal=data['route']=='normal-retained-reader-loop-scope-v1'
    explicit_admitted=data.get('normal_gate')=='admitted'
    marked_admitted=normal or explicit_admitted or data.get('surface_frontend')=='lean'
    if 'normal_gate' in data:
        assert explicit_admitted and data['route']=='ordinary-explicit-reader-policy-controls-v1'
    internal = data['route'] in ('internal-retained-reader-loop-scope-v1','internal-shared-reader-loop-scope-v1')
    assert data.get('normal_admission',False) is normal
    sharing=data['route']=='internal-shared-reader-loop-scope-v1'
    assert data.get('terminal_sharing',False) is sharing
    for name in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[name])
    suite = data.get('source_suite', 'baseline')
    if explicit_admitted:assert suite=='baseline'
    freezes = dict(reader='bc8d751', scalar_policies='170ad41e', explicit_sources='a03c7cd6')
    if suite != 'baseline':
        assert suite in ('malformed-cleanup', 'wrong-break','terminal-narrow','terminal-shadow','terminal-nested',
            'terminal-wrong-shadow','terminal-wrong-nested')
        if suite == 'malformed-cleanup':
            freezes['malformed_cleanup'] = '6f107211'
        if suite.startswith('terminal-'):
            assert internal or normal
            freezes['terminal_sharing']='a07b9a09'
        if suite.startswith('terminal-wrong-'):freezes['wrong_tail_mutations']='b8509526'
    assert data['oracle_freezes'] == freezes
    commands = {c['label']: c for c in data['commands']}
    assert len(commands) == len(data['commands'])
    for label, row in commands.items():
        assert 'outcome' not in row
        if label.startswith('normal-closed-'):
            assert row['exit_code'] == 2 and not row['stdout']
            diagnostic = json.loads(row['stderr'])['diagnostic']
            assert diagnostic['code'] == 'S_SCOPE' and 'loops' in diagnostic['message']
        else:
            assert row['exit_code'] == 0 and not row['stderr']
    assert {k for k in commands if k.startswith('normal-closed-')} == {
        *([] if marked_admitted else ['normal-closed-keep','normal-closed-replace'])}
    assert {k for k in commands if k.startswith('normal-admitted-')} == {
        *(['normal-admitted-keep','normal-admitted-replace'] if marked_admitted else [])}
    if marked_admitted:
        for policy in ('keep','replace'):
            assert json.loads(commands['normal-admitted-'+policy]['stdout'])['status']=='checked'
    cases = {policy: {c['id']: c for c in rows} for policy, rows in corpus(suite).items()}
    seen, emitted = set(), set()
    for row in data['runs']:
        receiver, policy, strategy, name = (row[k] for k in ('receiver', 'policy', 'strategy', 'case'))
        assert strategy in ('inline', 'shared')
        case = cases[policy][name]
        prefix = policy + '-' + strategy
        if receiver == 'reference':
            mode = 'reference'
            label = prefix + '-' + name
            actual = json.loads(commands[label + '-reference']['stdout'])
            wanted = reference_expected(case)
            assert commands[label + '-reference']['argv'][1:5] == [
                'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/results/Reference.lean']
        else:
            assert receiver == 'native'
            mode = row['mode']
            assert mode in MODES
            label = prefix + '-' + case['entry']
            build = commands[label + '-' + mode + '-build']['argv']
            assert build[1:2+len(MODES[mode])] == ['-std=c11', *MODES[mode]]
            assert build[-4:-2] == ['$RUNS/native/' + label + '/generated.c',
                                   '$VIVE_ROOT/surface/tests/resources/failure-scope/loops/observer.c']
            grant = commands[label + '-export']['argv']
            assert grant[-2:] == ['--trust-foreign-module',
                                 '$VIVE_ROOT/surface/tests/resources/loops/provider.vive']
            actual = json.loads(commands[prefix + '-' + mode + '-' + name]['stdout'])
            wanted = case['expected']
        assert row['observed'] == actual == wanted
        emission = commands[label + '-emit']['argv']
        if internal:
            assert emission[1:3] == ['$VIVE_ROOT/surface/tests/resources/failure-scope/loops/emit.py',
                                    '$RUNS/marked-' + policy + '.surface.vive']
            declaration = commands[label + '-declarations']
            assert declaration['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/declarations',
                                          emission[emission.index('--provider')+1]]
            interface = json.loads(declaration['stdout'])
            assert {p['name'] for p in interface['procedures']} >= {'open_reader', 'read_reader', 'close_reader'}
            assert ('--share-terminals' in emission) is sharing
        else:
            assert emission[:3] == ['$VIVE_ROOT/surface/vive', 'emit-core-export',
                '$RUNS/marked-'+policy+'.surface.vive' if normal else
                '$VIVE_ROOT/surface/tests/resources/failure-scope/loops/manual-' + policy + '.vive']
        assert emission[emission.index('--calls')+1] == strategy
        assert emission[emission.index('--entry')+1] == case['entry']
        assert commands[label + '-check']['argv'] == [
            '$VIVE_ROOT/core/.lake/build/bin/vive', 'check', emission[-1]]
        key = (receiver, policy, strategy, mode, name)
        assert key not in seen
        seen.add(key)
        emitted.add(label)
    wanted = {(receiver, policy, strategy, mode, name) for policy, rows in cases.items()
        for strategy in ('inline', 'shared') for name in rows
        for receiver, modes in [('reference', ['reference']), ('native', MODES)] for mode in modes}
    assert seen == wanted
    total = sum(map(len, cases.values())) * 2
    assert data['reference_observations'] == total and data['native_observations'] == total * 3
    controls = set()
    for row in data['controls']:
        assert row['admitted'] and row['detected']
        strategy, mode = row['strategy'], row['mode']
        if suite.startswith('terminal-wrong-'):
            assert (internal or normal) and row['id']==suite
            case=next(iter(cases[row['policy']].values()))
            assert row['intended']==case['intended'] and row['observed']==case['expected']
            assert row['intended']['value']==(7 if suite.endswith('shadow') else 0)
            assert row['observed']['value']==(5 if suite.endswith('shadow') else 1)
            assert {k:v for k,v in row['intended'].items() if k!='value'}=={k:v for k,v in row['observed'].items() if k!='value'}
            key=strategy,mode,row['policy'];assert key not in controls;controls.add(key)
            continue
        if suite == 'wrong-break':
            assert (internal or normal) and row['id'] == 'include-value-after-break'
            policy = row['policy']
            case = cases[policy]['break-preserves-reader']
            assert row['intended'] == case['intended']
            assert row['observed'] == case['expected']
            assert row['intended']['value'] == 2 and row['observed']['value'] == 5
            key = (strategy, mode, policy)
            assert key not in controls
            controls.add(key)
            continue
        assert row['id'] == 'opposite-policy'
        for policy in ('keep', 'replace'):
            actual = json.loads(commands[policy + '-' + strategy + '-' + mode + '-read-and-close-errors']['stdout'])
            assert row[policy] == actual == cases[policy]['read-and-close-errors']['expected']
        key = (strategy, mode)
        assert key not in controls
        controls.add(key)
    wanted_controls = ({(s, m) for s in ('inline', 'shared') for m in MODES} if suite == 'baseline'
        else {(s, m, p) for s in ('inline', 'shared') for m in MODES for p in cases}
        if suite=='wrong-break' or suite.startswith('terminal-wrong-') else set())
    assert controls == wanted_controls
    if internal:
        captured = set()
        for row in data['surface']:
            label = row['label']
            assert label not in captured
            captured.add(label)
            policy = label.split('-', 1)[0]
            source = scope_source(policy, suite)
            assert row['source'] == source
            assert row['path'] == '$RUNS/marked-' + policy + '.surface.vive'
            reply = json.loads(commands[label + '-emit']['stdout'])
            emission = commands[label + '-emit']['argv']
            assert row['strategy'] == emission[emission.index('--calls')+1]
            assert row['entry'] == emission[emission.index('--entry')+1]
            for field in ('status', 'source', 'report', 'mappings'):
                assert row[field] == reply[field]
            assert row['status'] == 'experimental-loop-emission'
            report = row['report']
            assert report['experimental'] is True and report['public_admission'] is False
            assert custody_checked(report) and report['loop_scope'] is True
            assert report['marked_owners'] == (1 if suite.endswith('nested') else 2)
            assert report['failure_sites']>= (0 if suite.endswith('nested') else 1)
            cost=report['scope_cost'] if 'ownership_checked' in report else report['expanded_syntax_nodes']
            assert 0 < cost <= 8192
            if sharing:
                shared=report['terminal_sharing'];count=0 if suite in ('terminal-shadow','terminal-nested') or suite.startswith('terminal-wrong-') else 1
                assert shared['experimental'] is True and shared['rewrites']==len(shared['origins'])==count
                for origin in shared['origins']:
                    assert origin['replacement']=='break'
                    tails=[]
                    for key in ('original_tail','shared_tail'):
                        assert len(origin[key])==2
                        excerpts=[]
                        for span in origin[key]:
                            assert span['source']=='marked-'+policy+'.surface.vive'
                            start,end=span['start'],span['end'];assert start['line']==end['line']
                            excerpt=source.splitlines()[start['line']-1][start['column']-1:end['column']-1]
                            excerpts.append(excerpt)
                        tails.append(excerpts)
                    assert tails[0]==tails[1] and tails[0][0]=='done:=close_reader(h)?;'
                    assert tails[0][1]==('return Ok(Total(Small(value)));' if suite=='terminal-narrow' else 'return Ok(total);')
                    assert origin['original_tail']!=origin['shared_tail']
            else:assert 'terminal_sharing' not in report
            assert row['mappings']
            lines = source.splitlines()
            for mapping in row['mappings']:
                assert mapping['source'] == 'marked-' + policy + '.surface.vive'
                assert 0 < mapping['line'] <= len(lines)
                assert 0 < mapping['column'] <= len(lines[mapping['line']-1])
        assert captured == emitted
    if normal:
        captured=set()
        for row in data['surface']:
            label=row['label'];assert label not in captured;captured.add(label)
            policy=label.split('-',1)[0];source=scope_source(policy,suite)
            assert row['source']==source and row['path']=='$RUNS/marked-'+policy+'.surface.vive'
            assert row['api']==json.loads(commands[label+'-api']['stdout']) and row['api']['profile']=='scalar-0'
            assert row['api']['domains']==dict(Byte=[0,63],Code=[0,63],Count=[0,3],Mode=[0,5],Total=[0,255])
            assert row['api']['functions']=={row['entry']:dict(parameters=[['limit','Count'],['mode','Mode'],['value','Byte']],
                result=dict(Result=['Total','Code']))}
            emission=commands[label+'-emit']['argv'];query=commands[label+'-api']['argv']
            assert query==['$VIVE_ROOT/surface/vive','api',row['path'],'--entry',row['entry'],'--core-library',
                emission[emission.index('--core-library')+1],'--core-query','compiled','--lake','$LAKE']
            assert row['strategy']==emission[emission.index('--calls')+1] and row['entry']==emission[emission.index('--entry')+1]
            assert row['mappings']['source']=='marked-'+policy+'.surface.vive' and row['mappings']['mappings']
            assert '--map' in emission and emission[emission.index('--map')+1]==emission[-1].removesuffix('.vive')+'.map.json'
            for mapping in row['mappings']['mappings']:
                assert mapping['source']==row['mappings']['source']
                assert 0<mapping['line']<=len(source.splitlines()) and 0<mapping['column']<=len(source.splitlines()[mapping['line']-1])
        assert captured==emitted


def validate_reconciliation(data):
    assert data['status'] == 'passed' and data['source_dirty'] is False
    assert data['route'] == 'loop-core-reconciliation-v1'
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    directory = Path(__file__).resolve().parents[5] / 'docs/research/results/module-failure-loops'
    commands = {row['label']: row for row in data['commands']}
    assert len(commands) == len(data['commands'])
    wanted, priors = set(), []
    counts = dict(admissions=0, declaration_snapshots=0, exact_c=0)
    for kind, filename in [('baseline', 'internal-scope'), ('malformed', 'internal-malformed'), ('mutation', 'wrong-break')]:
        old = expand(json.loads((directory / (filename + '.json')).read_text()))
        validate(old)
        priors.append(dict(kind=kind, source=old['source_revision'], core_tools=old['core_tools_built_from']))
        for prior in old['commands']:
            argv = prior['argv']
            if argv[:2] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check']:
                category = 'admissions'
            elif argv[0] == '$VIVE_ROOT/core/.lake/build/bin/declarations':
                category = 'declaration_snapshots'
            elif argv[0] == '$VIVE_ROOT/core/.lake/build/bin/nativeC':
                category = 'exact_c'
            else:
                continue
            label = kind + '-' + prior['label']
            wanted.add(label)
            current = commands[label]
            assert current['exit_code'] == 0 and not current['stderr'] and 'outcome' not in current
            placeholder = '$' + kind.upper() + '_RUNS'
            assert current['argv'] == [value.replace('$RUNS', placeholder) for value in argv]
            if category == 'declaration_snapshots':
                index = current['stdout_receipt']
                assert type(index) is int and 0 <= index < len(data['stdout_pool'])
                assert json.loads(data['stdout_pool'][index]) == json.loads(prior['stdout'].replace('$RUNS', placeholder))
            elif category == 'exact_c':
                assert current['stdout_bytes'] == prior['stdout_bytes']
            counts[category] += 1
    assert data['prior'] == priors
    assert set(commands) == wanted
    assert counts == dict(admissions=116, declaration_snapshots=116, exact_c=16)
    assert all(data[key] == value for key, value in counts.items())
