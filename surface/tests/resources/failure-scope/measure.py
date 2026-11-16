#!/usr/bin/env python3
"""Offline source/context and generated-artifact inventory; not agent usage."""
import argparse
from importlib.metadata import version
import importlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.native import Provider, check

runner = importlib.import_module('surface.tests.resources.failure-scope.check')
evidence = importlib.import_module('surface.tests.resources.failure-scope.evidence')


def canonical(source):
    """Drop full-line Vive comments/blank lines; preserve token-bearing spelling."""
    return '\n'.join(line for line in source.splitlines()
                     if line.strip() and not line.lstrip().startswith('#')) + '\n'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts', required=True, type=Path)
    p.add_argument('--report', required=True, type=Path)
    args = p.parse_args()
    import tiktoken
    out = args.artifacts.resolve()
    qualified = json.loads((out / 'report.json').read_text())
    evidence.validate(evidence.archive(qualified))
    revision = subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip()
    paths = ['core', 'surface/tests/native.py', 'surface/tools/native_frontend.py', str(runner.BASE.relative_to(ROOT)),
             str((HERE / 'client.vive.in').relative_to(ROOT)),
             str((HERE / 'control-keep.vive').relative_to(ROOT)),
             str((HERE / 'source-neighbors.json').relative_to(ROOT))]
    assert not subprocess.check_output(['git','status','--porcelain','--',*paths], cwd=ROOT, text=True).strip()
    subprocess.run(['git','diff','--exit-code',qualified['source_revision'],revision,'--',*paths],
                   cwd=ROOT, check=True, capture_output=True)
    _, forms = runner.corpus()
    shared_paths = [runner.BASE / 'provider.vive', runner.native.PEER / 'choice.vive',
        runner.native.PEER / 'handles.vive', runner.BASE / 'provider.c',
        runner.BASE / 'host.c', runner.native.PEER / 'allocations.h']
    shared = {str(path.relative_to(ROOT)):path.read_text() for path in shared_paths}
    provider = out / 'native-providers/original/provider.vive'
    interface_text = provider.with_suffix('.json').read_text()
    library = Provider(provider, json.loads(interface_text))
    checked_forms = {
        name: check(form['source'], library, experimental_failure_scopes=True, isolated_failure_scopes=True)
        for name, form in forms.items() if form['admission'] == 'admit'
    }
    result = dict(status='counted', source_revision=revision, qualified_revision=qualified['source_revision'],
        tokenizer_version=version('tiktoken'), tokenizers={}, artifacts=[],
        contexts_scope='Offline actual complete Core declaration JSON and checked Surface entry API snapshots, not matched agent retrieval workflows',
        source_scope='Raw source plus separate comment/blank-line-free Vive counts; shared source is charged once on each side',
        excluded='Compiler/toolchain/standard headers, test oracles, model teaching, requests, repairs, reasoning, generated-source inspection and actual agent usage; no amortization assumed',
        limits='One public development workload, finite behavior corpus only. Fixture ELF/text includes the identical instrumented provider/observer and is not a production deployment or performance result. Whole-agent/aggregate 2x gate remains open.')
    for name in ('o200k_base','cl100k_base'):
        encoding = tiktoken.get_encoding(name)
        count = lambda text: len(encoding.encode(text))
        files = {path:dict(raw=count(text), canonical_vive=count(canonical(text)) if path.endswith('.vive') else None)
                 for path,text in shared.items()}
        shared_total = sum(row['raw'] for row in files.values())
        rows = []
        for form, spec in forms.items():
            if spec['admission'] != 'admit':
                continue
            policy = spec['policy']
            control = runner.BASE / 'control.vive' if policy == 'replace' else HERE / 'control-keep.vive'
            text = control.read_text()
            surface, core = count(spec['source']), count(text)
            clean_surface, clean_core = count(canonical(spec['source'])), count(canonical(text))
            checked = checked_forms[form]
            rows.append(dict(form=form, policy=policy, surface=surface, core=core,
                canonical_surface=clean_surface, canonical_core=clean_core,
                surface_over_core=surface/core, canonical_surface_over_core=clean_surface/clean_core,
                surface_over_core_with_shared=(surface+shared_total)/(core+shared_total),
                core_source=str(control.relative_to(ROOT)),
                checked_entry_api_minified_tokens=count(json.dumps(checked.api('run'), separators=(',',':')))))
        result['tokenizers'][name] = dict(forms=rows, shared_files=files, shared_total=shared_total,
            complete_core_declaration_pretty_tokens=count(interface_text),
            complete_core_declaration_minified_tokens=count(json.dumps(json.loads(interface_text),separators=(',',':'))))
    subjects = [(name,strategy) for name,f in forms.items() if f['admission']=='admit'
                for strategy in ('inline','shared')]
    subjects += [('manual-'+policy,'core') for policy in ('replace','keep')]
    for subject,strategy in subjects:
        directory = out / 'native' / (subject+'-'+strategy+'-original')
        source = directory / ('control.vive' if strategy=='core' else 'emitted.vive')
        binary = directory / 'O2'
        command = ['size','-A',str(binary)]
        receipt = subprocess.run(command,capture_output=True,text=True,check=True)
        assert not receipt.stderr
        text_size = next(int(line.split()[1]) for line in receipt.stdout.splitlines() if line.startswith('.text '))
        result['artifacts'].append(dict(subject=subject,strategy=strategy,core_lines=len(source.read_text().splitlines()),
            generated_c_bytes=(directory/'generated.c').stat().st_size,fixture_elf_bytes=binary.stat().st_size,
            fixture_text_bytes=text_size,size_command=['size','-A','$ARTIFACTS/native/'+directory.name+'/O2'],
            size_stdout=receipt.stdout.replace(str(out),'$ARTIFACTS'),
            failure_scope_plan=(None if strategy=='core' else checked_forms[subject].observation['failure_scope_report'])))
    args.report.parent.mkdir(parents=True,exist_ok=True)
    args.report.write_text(json.dumps(result,indent=2)+'\n')
    print('Counted source, shared fixture, API snapshots and generated artifacts; no agent gate claim')


if __name__ == '__main__':
    main()
