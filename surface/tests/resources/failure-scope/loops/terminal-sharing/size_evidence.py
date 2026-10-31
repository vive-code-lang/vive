"""Require all matched native rows and recompute the text-only size gates."""
import importlib
import json
from pathlib import Path
import re

runtime=importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
PUBLIC=ROOT/'docs/research/results/module-failure-loops/terminal-sharing'


def validate(data):
    assert data['status']=='passed' and data['route']=='matched-reader-terminal-size-v1' and data['source_dirty'] is False
    for key in ('source_revision','qualification_source','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',data[key])
    assert data['reference_observations']==300 and data['native_observations']==900
    assert data['default_admission'] is False and data['whole_agent_gate'] is False
    names=['explicit','original','original-narrow','original-shadow','original-nested',
        'shared','malformed','wrong-break','shared-narrow','shared-shadow','shared-nested']
    records={name:runtime.expand(json.loads((PUBLIC/(name+'.json')).read_text())) for name in names}
    for report in records.values():
        runtime.validate(report)
        assert report['source_revision']==data['qualification_source'] and report['core_tools_built_from']==data['core_tools_built_from']
    assert sum(r['reference_observations'] for r in records.values())==300
    assert sum(r['native_observations'] for r in records.values())==900
    commands={r['label']:r for r in data['commands']};assert len(commands)==len(data['commands'])==72
    for row in commands.values():assert row['exit_code']==0 and not row['stderr'] and 'outcome' not in row
    wanted=[];keys=[]
    for policy in ('keep','replace'):
        for strategy in ('inline','shared'):
            for entry in ('run','early'):
                key=policy,strategy,entry;keys.append(key);label='-'.join(key)
                row=next(r for r in data['native'] if (r['policy'],r['strategy'],r['entry'])==key)
                versions=[]
                for variant in ('explicit','original','shared'):
                    prefix=variant+'-'+label;binary='$RUNS/'+variant+'/native/'+label+'/O2';value=row[variant]
                    prior={c['label']:c for c in records[variant]['commands']}
                    assert prior[label+'-O2-build']['argv'][:3]==['clang-18','-std=c11','-O2']
                    versions.append(prior['compiler-version']['stdout'])
                    for suffix,argv in [('sections',['size','-A','-d',binary]),('symbols',['nm','-S','--size-sort',binary]),
                            ('dependencies',['readelf','-d',binary])]:
                        command=prefix+'-'+suffix;wanted.append(command);assert commands[command]['argv']==argv
                    sections={f[0]:int(f[1]) for line in commands[prefix+'-sections']['stdout'].splitlines()
                        if len(f:=line.split())==3 and f[0].startswith('.') and f[1].isdigit()}
                    assert value['text_bytes']==sections['.text']
                    size=next(int(line.split()[1],16) for line in commands[prefix+'-symbols']['stdout'].splitlines()
                        if len(line.split())==4 and line.split()[3]=='vive_loop')
                    assert value['export_bytes']==size and value['elf_bytes']>value['text_bytes']>size>0
                    assert value['c_bytes']==prior[label+'-export']['stdout_bytes']
                    assert value['needed']==re.findall(r'\(NEEDED\).*?\[([^]]+)\]',commands[prefix+'-dependencies']['stdout'])
                assert versions[0]==versions[1]==versions[2]
                assert row['explicit']['needed']==row['original']['needed']==row['shared']['needed']
    assert list(commands)==wanted and [(r['policy'],r['strategy'],r['entry']) for r in data['native']]==keys
    assert data['size_gate']==dict(no_regression_to_explicit=all(r['shared']['text_bytes']<=r['explicit']['text_bytes'] for r in data['native']),
        no_regression_to_original=all(r['shared']['text_bytes']<=r['original']['text_bytes'] for r in data['native']))
