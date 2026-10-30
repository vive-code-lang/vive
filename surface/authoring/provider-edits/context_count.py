#!/usr/bin/env python3
"""Actual same-snapshot context and conservative source-disclosure accounting."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tools import edit, provider_snapshot, resource_edit

FIXTURES = ROOT/'surface/tests/editing/provider-snapshot'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--artifacts', required=True, type=Path)
    args = parser.parse_args()
    import tiktoken
    assert tiktoken.__version__ == '0.12.0'
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute(); os.environ['LAKE'] = str(lake)
    cases = json.loads((FIXTURES/'context-cases.json').read_text())['cases']
    report = dict(status='running', source_revision=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_dirty=bool(subprocess.check_output(['git', 'status', '--porcelain', '--',
            'core', 'surface/compiler', 'surface/tools', str(Path(__file__).parent)], cwd=ROOT, text=True).strip()),
        tokenizer='tiktoken '+tiktoken.__version__, cases=[],
        scope='Four disclosed development inspections. Same checker, no model/native execution or whole-agent gate.')
    def save():
        p = out/'report.tmp'; p.write_text(json.dumps(report, indent=2)+'\n'); p.replace(out/'report.json')
    def serial(value): return json.dumps(value, separators=(',', ':'), ensure_ascii=False)

    save()
    try:
        for case in cases:
            directory = out/case['id']; directory.mkdir()
            for source in (FIXTURES/'fixtures').glob('*.vive'): shutil.copyfile(source, directory/source.name)
            if case['fixture'] == 'modules':
                for source in (FIXTURES/'modules').glob('*.vive'): shutil.copyfile(source, directory/source.name)
            elif case['fixture'] == 'file':
                source = ROOT/'surface/tests/editing/physical-files'
                shutil.copyfile(source/'helper.vive', directory/'client.vive')
                shutil.copyfile(source/'file-provider.vive', directory/'provider.vive')
            os.chdir(directory)
            source, provider = Path('client.vive'), Path('provider.vive')
            if case['fixture'] == 'ticket-policy':
                before = resource_edit.inspect(source, 'run', provider, core_query='compiled')
                body = json.loads((FIXTURES/'edit-cases.json').read_text())['stages'][-1]['edit']['body']
                resource_edit.apply(source, 'run', before['revision'], body, provider, core_query='compiled')
            queries, snapshots = [], []
            capture = provider_snapshot.capture
            def observed(*a, **kw):
                value = capture(*a, **kw); queries.append(kw['engine']); snapshots.append(value); return value
            with patch.object(provider_snapshot, 'capture', observed):
                basic = resource_edit.inspect(source, case['entry'], provider, core_query='compiled')
                assert len(queries) == 2
                selected = resource_edit.inspect(source, case['entry'], provider,
                                                  core_query='compiled', include_context=True)
            assert queries == ['compiled']*4
            assert {k:v for k,v in selected.items() if k not in ('context','context_status')} == basic
            context = selected['context']
            assert selected['context_status'] == 'checked-signatures'
            assert context['domains'] == case['domains'], (case['id'], context['domains'])
            assert case['body_contains'] in basic['body']
            assert context['functions'][case['entry']]['body'] == basic['body']
            assert context['boundaries']['signatures'] == 'not behavior summaries'
            assert context['boundaries']['custody'] == 'no flow-sensitive obligation map'
            assert context['boundaries']['core_admission'] == 'not-run'
            if 'resource' in case:
                assert context['resources'][case['resource']]['trap_finalizer'] == case['finalizer']
                assert context['functions'][case['finalizer']]['parameters'][0][-1] == 'take'
            if 'omitted_module_body' in case:
                imported = [v for v in context['functions'].values() if v.get('source') == case['omitted_module_body']]
                assert len(imported) == 1 and imported[0]['body'].startswith('omitted;')
            graph, _ = edit.source_graph(source, source.read_bytes())
            surface = graph.source_files()
            provider_sources = {os.path.relpath(p, directory):text for p,text in snapshots[0].sources}
            adapter = (ROOT/'surface/tests/editing/physical-files/file-observer.c').read_text() if case['fixture']=='file' else ''
            payloads = {}
            for label, value in [('basic', basic), ('selected', selected)]:
                request = dict(operation='inspect', source='client.vive', entry=case['entry'],
                    provider='provider.vive', core_query='compiled', include_context=label=='selected')
                payloads[label] = dict(request=serial(request), reply=serial(value))
            counts = {}
            for codec in ('cl100k_base','o200k_base'):
                enc = tiktoken.get_encoding(codec); n = lambda value:len(enc.encode(value, disallowed_special=()))
                row = {label:sum(n(v) for v in payload.values()) for label,payload in payloads.items()}
                row.update(surface_source=sum(n(v) for v in surface.values()),
                    provider_source=sum(n(v) for v in provider_sources.values()), foreign_test_adapter=n(adapter))
                row['full_disclosure'] = row['basic']+row['surface_source']+row['provider_source']+row['foreign_test_adapter']
                row['selected_with_full_provider'] = row['selected']+row['provider_source']+row['foreign_test_adapter']
                counts[codec] = row
            report['cases'].append(dict(id=case['id'], status='passed', captures_per_inspection=2,
                payloads=payloads, surface_sources=surface, provider_sources=provider_sources,
                foreign_test_adapter=adapter, counts=counts,
                limitations=['Signatures omit provider/helper behavior and caller bodies; tests/intent require separate context.',
                             'Conservative selected subtotal retains all provider/adapter source; no reasoning/repair/schema accounting.',
                             'Selected body and metadata duplication is charged, not hidden.']))
            save(); print(case['id'], counts, flush=True)
        report['status'] = 'passed'; save()
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__': main()
