"""Preserve literal mutant predictions, foreign traces and zero-word tool evidence."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
FLAGS = ['-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']


def commands(data):
    result = {r['label']: r for r in data['commands']}
    assert len(result) == len(data['commands'])
    for row in result.values(): assert 'outcome' not in row
    for label, row in result.items():
        if label.endswith('-sanitized-build'):
            assert row['argv'][2:2+len(FLAGS)] == FLAGS
    return result


def native(rows, expected):
    assert {(r['mode'],r['placement']) for r in rows} == {
        (m,p) for m in ('O0','O2','sanitized') for p in ('left','right')}
    assert len(rows)==6 and all(r['observed']==expected for r in rows)


def validate_mutants(data):
    assert data['status']=='passed' and data['route']=='position-admitted-mutants-v1'
    receipts=commands(data);assert all(r['exit_code']==0 for r in receipts.values())
    contract=json.loads((HERE/'position-mutants.json').read_text())
    assert len(data['subjects'])==len(contract['mutants'])==6
    for row, mutation in zip(data['subjects'],contract['mutants']):
        assert row['id']==mutation['id'] and row['mutation']==mutation
        if mutation['corpus']=='position-mutants.json': case=contract['holdout']
        else:
            corpus=json.loads((HERE/mutation['corpus']).read_text())
            case=next(c for c in corpus['cases'] if c['id']==mutation['program'])
        original=next(r for r in case['observations'] if r['id']==mutation['case'])
        assert row['source']==case['source'] and row['original_case']==original
        assert row['original_core']!=row['changed_core'] and row['original_model']!=row['changed_model']
        assert row['original_mapping']['mappings'] and 'changed_mapping' not in row
        wanted=dict(ok=original['ok'],words=original['words'],trace=original.get('trace',[]))
        predicted=mutation['mutant']
        for state, answer in (('original',wanted),('changed',predicted)):
            ref=row[state+'_reference']
            tape=dict(id=original['id'],bytes=list(bytes.fromhex(original['hex'])),inputs=original['inputs'],
                      ok=answer['ok'],words=answer['words'],fault=None)
            assert ref['input']==tape
            assert ref['observed']==dict(cases=1,fault_sites=[],observations=[dict(
                id=original['id'],ok=answer['ok'],words=answer['words'],fault=None,unchanged_memory=True,allocations=0)])
            native(row[state+'_native'],answer)
            assert receipts[row['id']+'-'+state+'-reference']['exit_code']==0
            for mode in ('O0','O2','sanitized'):
                for placement in ('left','right'):
                    receipt=receipts[row['id']+'-'+state+'-'+mode+'-'+placement]
                    assert receipt['argv'][1:]==[original['hex'],*map(str,original['inputs']),placement]
                    assert json.loads(receipt['stdout'])==answer
        ref_detected=(wanted['ok'],wanted['words'])!=(predicted['ok'],predicted['words'])
        assert row['reference_detected'] is mutation['reference_detected'] is ref_detected
        assert row['native_detected'] is mutation['native_detected'] is (wanted!=predicted)
        for label in (row['id']+'-admit',row['id']+'-changed-admit'):
            assert receipts[label]['stdout'].startswith('checked ')
    assert data['core_admissions']==18 and data['reference_observations']==12 and data['native_observations']==72
    assert data['reference_detections']==4 and data['native_detections']==6


def validate_tools(data):
    assert data['status']=='passed' and data['route']=='normal-position-tools-v1'
    receipts=commands(data);contract=json.loads((HERE/'position-tools.json').read_text())
    assert len(data['cases'])==4 and len(data['artifacts'])==8
    cases={(r['case'],r['state']):r for r in data['cases']}
    artifacts={r['subject']:r for r in data['artifacts']}
    assert len(cases)==4 and len(artifacts)==8
    for case in contract['cases']:
        for state in ('original','edited'):
            record=cases[case['id'],state]
            assert record['api']['profile']==record['context']['profile']=='scalar-0-readonly-bytes'
            assert record['context']['boundaries']['core_admission']=='not-run'
            assert record['context']['functions']['run']['parameters']==[['input','Bytes','view']]
            expected=dict(case['files'])
            if state=='edited':
                text=expected[case['edit_file']];begin=text.index('{return probe(');end=text.index('}',begin)+1
                expected[case['edit_file']]=text[:begin]+contract['after_body']+text[end:]
            assert record['files']==expected
            for strategy in ('inline','shared'):
                label=case['id']+'-'+state+'-'+strategy;artifact=artifacts[label]
                assert artifact['source']==expected['source.vive'] and artifact['mapping']['mappings']
                assert '#include "generated.c"' in artifact['bridge']
                assert 'return vive_zero(input,count,first,second);' in artifact['bridge']
                rows=contract[state]
                tape=[dict(id=r['id'],bytes=list(bytes.fromhex(r['hex'])),inputs=[],ok=r['ok'],words=r['words'],fault=None) for r in rows]
                assert artifact['reference_input']==tape
                assert artifact['reference']==dict(cases=4,fault_sites=[],observations=[dict(
                    id=r['id'],ok=r['ok'],words=r['words'],fault=None,unchanged_memory=True,allocations=0) for r in rows])
                wanted={(m,p,r['id']):dict(ok=r['ok'],words=r['words'],trace=[])
                        for m in ('O0','O2','sanitized') for p in ('left','right') for r in rows}
                actual={(r['mode'],r['placement'],r['case']):r['observed'] for r in artifact['native']}
                assert len(artifact['native'])==24 and actual==wanted
                for (mode,placement,case_id),answer in wanted.items():
                    receipt=receipts[label+'-'+mode+'-'+placement+'-'+case_id]
                    row=next(r for r in rows if r['id']==case_id)
                    assert receipt['argv'][1:]==[row['hex'],'0','0','0',placement]
                    assert json.loads(receipt['stdout'])==answer
                assert receipts[label+'-admit']['stdout'].startswith('checked ')
        before,after=cases[case['id'],'original'],cases[case['id'],'edited']
        assert before['api']['fingerprint']==after['api']['fingerprint']
        assert before['context']['revision']!=after['context']['revision']
        for suffix in ('edited-stale-helper','edited-stale-root','retarget-stale'):
            row=receipts[case['id']+'-'+suffix]
            assert row['exit_code']==2 and json.loads(row['stderr'])['code']=='E_STALE'
        invalid=receipts[case['id']+'-edited-invalid']
        assert invalid['exit_code']==2 and json.loads(invalid['stderr'])['diagnostic']['code']=='S_CONSTANT'
    assert data['core_admissions']==8 and data['reference_observations']==32 and data['native_observations']==192
    assert data['stale_refusals']==6 and data['invalid_edit_refusals']==2
