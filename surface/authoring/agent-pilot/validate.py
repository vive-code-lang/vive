"""Recheck retained observations and accounting, independently of summary claims."""
import json
from pathlib import Path
import sys

from retain import expand
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from oracles import expected, inputs


def validate(record):
    data = expand(record); cohort = data['cohort']
    assert cohort['status']=='complete'
    tasks = json.loads((HERE.parent/'tasks.json').read_text())['tasks']
    order = [(t['id'],lang) for i,t in enumerate(tasks) for lang in
             (('surface','core') if i%2==0 else ('core','surface'))]
    assert [(t['id'],t['language']) for t in cohort['tasks']]==order
    totals = {lang:dict(tokens=0,accepted=0,requests=0,first=0) for lang in ('surface','core')}
    if cohort.get('mode')=='repairs':
        assert cohort['seed_qualification_complete'] and cohort['repair_freeze']=='5eb6436a'
        assert set(cohort['seeds'])=={name+'-'+language for name,language in order}
        for name,language in order:
            seed = cohort['seeds'][name+'-'+language]
            assert seed['source']==(HERE/'repairs'/language/(name+'.vive')).read_text()
            expected_stage = ('surface-check-and-lower' if language=='surface' else 'core-load-check-export') if name=='clamp' else 'reference'
            assert not seed['grade']['accepted'] and seed['grade']['stage']==expected_stage
            if name!='clamp':
                assert seed['grade']['feedback'].startswith('reference: input ')
                assert all(c['exit_code']==0 and not c['timed_out'] for c in seed['grade']['commands'])
    for task in cohort['tasks']:
        assert 1 <= len(task['attempts']) <= 3 and task['finished']
        count = totals[task['language']]
        for attempt in task['attempts']:
            if cohort.get('mode')=='repairs':
                seed = cohort['seeds'][task['id']+'-'+task['language']]
                assert seed['source'] in attempt['prompt'] and seed['model_feedback'] in attempt['prompt']
            count['requests'] += 1
            usage = attempt['provider']['usage']
            total = sum(usage[k] for k in ('input_tokens','cache_creation_input_tokens','cache_read_input_tokens','output_tokens'))
            assert attempt['usage']['complete'] and attempt['usage']['total']==total
            assert attempt['usage']['raw']==usage
            assert attempt['provider']['modelUsage']['claude-opus-5-5']['canonicalModel']=='claude-opus-5-5'
            count['tokens'] += total
            grade = attempt['grade']
            if grade['accepted']:
                assert grade['stage']=='accepted'
                rows = []
                for values in inputs(task['id']):
                    want = expected(task['id'],values)
                    rows.append(dict(inputs=list(values),ok=want['status']=='ok',
                                     words=[want['value']] if want['status']=='ok' else [],fault=None))
                assert set(grade['observations'])=={'reference','clang-O0','clang-O2','gcc-O2','clang-san'}
                assert all(observed==rows for observed in grade['observations'].values())
                assert grade['input_count']==len(rows)
                assert all(c['exit_code']==0 and not c['timed_out'] for c in grade['commands'])
                san = [c for c in grade['commands'] if c['label']=='clang-san']
                assert len(san)==1 and not san[0]['stderr']
        assert task['accepted']==task['attempts'][-1]['grade']['accepted']
        count['accepted'] += task['accepted']
        count['first'] += task['attempts'][0]['grade']['accepted']
    for language,count in totals.items():
        summary = cohort['summary']['treatments'][language]
        assert (summary['known_provider_tokens'],summary['accepted'],summary['requests'],summary['first_submission_success'])==(
            count['tokens'],count['accepted'],count['requests'],count['first'])
    return data


if __name__=='__main__':
    count = '--counts' in sys.argv
    for path in (p for p in sys.argv[1:] if p!='--counts'):
        data = validate(json.loads(Path(path).read_text()))
        if count:
            import tiktoken
            assert tiktoken.__version__=='0.12.0'
            for name in data['cohort']['tokenizers']:
                encoder = tiktoken.get_encoding(name)
                for task in data['cohort']['tasks']:
                    if task['accepted']:
                        assert len(encoder.encode(task['attempts'][-1]['source'],disallowed_special=()))==task['final_source_tokens'][name]
                    for attempt in task['attempts']:
                        measured = sum(len(encoder.encode(attempt[field],disallowed_special=())) for field in ('system','prompt','response'))
                        assert measured==attempt['visible_tokens'][name]
        print(path+': validated')
