"""Recount the finite context screen without granting a whole-agent result."""
import json
from pathlib import Path
import re
import sys


def validate(data):
    import tiktoken
    assert data['status'] == 'passed' and data['source_dirty'] is False
    assert re.fullmatch('[0-9a-f]{40}', data['source_revision'])
    assert data['tokenizer'] == 'tiktoken '+tiktoken.__version__ == 'tiktoken 0.12.0'
    assert [c['id'] for c in data['cases']] == [
        'pure-helper', 'failure-policy', 'imported-helper', 'file-helper']
    for case in data['cases']:
        assert case['status'] == 'passed' and case['captures_per_inspection'] == 2
        sources, provider = case['surface_sources'], case['provider_sources']
        assert sources.get('client.vive') and provider.get('provider.vive')
        assert all(isinstance(s, str) and s for s in [*sources.values(), *provider.values()])
        replies = {}
        for label, payload in case['payloads'].items():
            assert label in ('basic', 'selected') and set(payload) == {'request', 'reply'}
            request, reply = (json.loads(payload[k]) for k in ('request', 'reply'))
            assert request == dict(operation='inspect', source='client.vive', entry=reply['entry'],
                provider='provider.vive', core_query='compiled', include_context=label=='selected')
            assert reply['core_admission'] == 'not-run' and reply['validation'] == 'surface-check-passed'
            assert re.fullmatch('[0-9a-f]{40}', reply['revision'])
            assert reply['body'] in sources['client.vive']
            replies[label] = reply
        basic, selected = replies['basic'], replies['selected']
        assert {k:v for k,v in selected.items() if k not in ('context', 'context_status')} == basic
        assert selected['context_status'] == 'checked-signatures'
        context = selected['context']
        assert context['functions'][basic['entry']]['body'] == basic['body']
        assert context['boundaries'] == dict(signatures='not behavior summaries',
            custody='no flow-sensitive obligation map', core_admission='not-run',
            revision='enclosing combined source revision; compiler, foreign implementations, tests and intent unbound')
        if case['id'] == 'failure-policy':
            assert context['domains']['Done'] == [0, 0]
            assert context['resources']['Ticket']['trap_finalizer'] == 'close_ticket'
        if case['id'] == 'file-helper':
            assert case['foreign_test_adapter']
        for codec in ('cl100k_base', 'o200k_base'):
            enc = tiktoken.get_encoding(codec)
            n = lambda s: len(enc.encode(s, disallowed_special=()))
            counts = {label:sum(n(s) for s in p.values()) for label,p in case['payloads'].items()}
            counts.update(surface_source=sum(n(s) for s in sources.values()),
                provider_source=sum(n(s) for s in provider.values()), foreign_test_adapter=n(case['foreign_test_adapter']))
            counts['full_disclosure'] = (counts['basic']+counts['surface_source']+
                                         counts['provider_source']+counts['foreign_test_adapter'])
            counts['selected_with_full_provider'] = (counts['selected']+counts['provider_source']+
                                                       counts['foreign_test_adapter'])
            assert counts == case['counts'][codec]


if __name__ == '__main__':
    for filename in sys.argv[1:]:
        validate(json.loads(Path(filename).read_text()))
        print('PASS:', filename)
