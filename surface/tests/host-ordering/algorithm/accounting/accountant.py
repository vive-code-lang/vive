#!/usr/bin/env python3
"""Frozen authored-source token accounting; no whole-agent or acceptance verdict."""
import argparse
from fractions import Fraction
import gzip
from importlib import import_module, metadata
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / '.git').exists() and (p / 'surface/compiler').is_dir())
OWNED = ROOT / '.local/object-model-research/ordering-accounting'
BASE = 'surface/tests/host-ordering/algorithm/'
MANIFEST_PIN = '3e37295bb421822a1f20e6646b646fee4fd5d91a'
PLAN_PIN = '762f20aafe6bc8f9c7e39c699b4698732a23ef36'
PINS = {
    'source_policy': ('source.vive', '871d511da16cdbb4324d32387585447828d2b322'),
    'source_wrappers': ('accessor-wrappers.vive', '2d069a776f8e3a7a5f79813207676d929a9eeb8e'),
    'core_control': ('core-accessor-control.vive', '7f190c8f6694c46f9f2cbb379a006c71e2e168bb'),
    'provider': ('provider.vive', 'c642f77a8de9e3138e9112d0a645eae759f83959'),
    'host': ('core/bench/defradb-ordering/host.vive', '062c7bfb846537c8f4d7c13666584d65e45c7fb6')}
QUALIFIED = {'source_main': 'd5955dc88076a304bf4530508893095a1c038018',
             'source_controlled': '80275e67aa8fa503612a0a9730f15e5f94038260',
             'core_a': 'd5955dc88076a304bf4530508893095a1c038018'}
MODULES = {'source_main': 'evidence', 'source_controlled': 'controlled_evidence', 'core_a': 'comparison_evidence'}
CORE_DOCS = ['core/bench/scalar-inputs/host-reads/README.md', 'core/spec/SPEC.html', 'core/spec/SPEC.md']
MATCHED_DEPENDENCIES = ['surface/compiler', 'surface/tools', 'surface/vive',
    'surface/tests/host-ordering/HostReference.lean', 'surface/tests/host-ordering/run_native.py',
    'surface/tests/host-ordering/run_source_runtime.py']


def require(ok, message):
    if not ok: raise ValueError(message)


def decode(raw):
    def unique(pairs):
        result = {}
        for k,v in pairs:
            require(k not in result, 'duplicate JSON field: ' + k); result[k] = v
        return result
    return json.loads(raw, object_pairs_hook=unique)


def git(*args):
    p = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, timeout=30)
    require(p.returncode == 0 and not p.stderr, 'Git read failed: ' + p.stderr.decode('utf-8', errors='replace'))
    return p.stdout


def receipt(path):
    raw = path.read_bytes()
    return decode(gzip.decompress(raw) if path.suffix == '.gz' else raw)


def qualifications(paths, manifest):
    """Use strict retained-evidence validators, then retain compact summaries.

    Never qualify by trusting a status/count summary alone. Validator source is
    bound to the receipt's immutable revision and clean working-tree Git blob.
    This authenticates neither a forged tool transcript nor an installed tool.
    """
    sys.path.insert(0, str(ROOT)); sys.dont_write_bytecode = True
    require(manifest['qualification_pins'] == QUALIFIED, 'unreviewed qualification pins')
    reports, summaries = {}, {}
    for key, path in paths.items():
        d = receipt(path); require(d['source_revision'] == QUALIFIED[key] and d['core_tools_built_from'] == QUALIFIED[key], 'unexpected fresh qualification pin: ' + key)
        module_path = BASE + MODULES[key] + '.py'
        expected_blob = git('rev-parse', d['source_revision'] + ':' + module_path).decode().strip()
        require(git('hash-object', module_path).decode().strip() == expected_blob, 'validator source differs from executed receipt: ' + key)
        require(git('status', '--porcelain', '--', module_path) == b'', 'dirty validator')
        module = import_module('surface.tests.host-ordering.algorithm.' + MODULES[key])
        validated = module.validate_report(d, *module.contracts())
        reports[key] = d
        summaries[key] = dict(receipt=str(path.resolve()), status=d['status'], source_revision=d['source_revision'],
            core_tools_built_from=d['core_tools_built_from'], coverage=d['coverage'], validation=validated,
            validator=dict(path=module_path, git_blob=expected_blob))
    review = manifest['core_compatibility_review']
    require(review['from'] == QUALIFIED['core_a'] and review['to'] == QUALIFIED['source_controlled'] and review['exact_paths'] == CORE_DOCS, 'unreviewed compatibility exception')
    changed = git('diff', '--name-only', review['from'], review['to'], '--', 'core').decode().splitlines()
    require(changed == CORE_DOCS, 'Core change extends beyond the exact reviewed evidence edits')
    pairs = [{"path":p, "before":git('rev-parse',review['from']+':'+p).decode().strip(),
              "after":git('rev-parse',review['to']+':'+p).decode().strip()} for p in CORE_DOCS]
    for p in MATCHED_DEPENDENCIES:
        values = [git('rev-parse', d['source_revision'] + ':' + p).decode().strip() for d in reports.values()]
        require(len(set(values)) == 1, 'executed compiler/observer dependency differs: ' + p)
    for label in ['rustc-version', 'rustc-target-cfg']:
        rows = [next(r for r in d['commands'] if r['label'] == label) for d in reports.values()]
        require(len({r['stdout'] for r in rows}) == 1, 'Rust identity/target differs')
    return summaries, dict(**review, git_blob_pairs=pairs)


def counted(raw, encodings):
    text = raw.decode('utf-8'); require(text.encode('utf-8') == raw, 'nonroundtripping UTF-8')
    return dict(utf8_bytes=len(raw), unicode_codepoints=len(text),
        lf_lines=raw.count(b'\n') + int(bool(raw) and not raw.endswith(b'\n')),
        final_lf=raw.endswith(b'\n'), tokens={name:len(enc.encode_ordinary(text)) for name,enc in encodings.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--measure', action='store_true', required=True)
    for key in QUALIFIED: parser.add_argument('--' + key.replace('_','-'), type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args(); out = args.output.resolve()
    require(out.is_relative_to(OWNED) and out != OWNED, 'output must be a fresh child of the owned private accounting directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', qualifications={}, measurements_released=False)
    def save():
        temporary=out/'report.tmp'; temporary.write_text(json.dumps(report,indent=2)+'\n'); temporary.replace(out/'report.json')
    save()
    try:
        manifest_raw=(HERE/'manifest.json').read_bytes(); manifest=decode(manifest_raw)
        manifest_path=(HERE/'manifest.json').relative_to(ROOT).as_posix()
        require(git('show',MANIFEST_PIN+':'+manifest_path)==manifest_raw, 'accounting scopes differ from frozen manifest')
        implementation_path=Path(__file__).resolve().relative_to(ROOT).as_posix()
        require(git('status','--porcelain','--',implementation_path,manifest_path)==b'', 'accountant or manifest is dirty')
        report['source_revision']=git('rev-parse','HEAD').decode().strip()
        report['accountant']=dict(path=implementation_path,git_blob=git('rev-parse',report['source_revision']+':'+implementation_path).decode().strip())
        report['manifest_pin']=MANIFEST_PIN
        require(manifest['comparison_plan']==dict(path=BASE+'comparison-plan.json',revision=PLAN_PIN), 'unreviewed comparison plan')
        require(manifest['tokenizer']['package']=='tiktoken' and manifest['tokenizer']['version']=='0.12.0' and manifest['tokenizer']['encodings']==['cl100k_base','o200k_base'] and manifest['tokenizer']['method']=='encode_ordinary', 'changed tokenizer contract')
        require(manifest['reuse_clients']==[1,10,100] and manifest['shared_dependencies_once']==['provider','host'], 'changed reuse/closure policy')
        require(set(manifest['files'])==set(PINS), 'changed five-file inventory')
        for name,(path,revision) in PINS.items():
            if name!='host': path=BASE+path
            require(manifest['files'][name]==dict(path=path,revision=revision), 'changed frozen file: '+name)
        report['manifest']=manifest
        report['qualifications'],report['compatibility_review']=qualifications({k:getattr(args,k) for k in QUALIFIED},manifest)
        plan_raw=git('show',PLAN_PIN+':'+BASE+'comparison-plan.json'); plan=decode(plan_raw)
        require(plan['accounting']['tokenizers']==manifest['tokenizer']['encodings'], 'tokenizers differ from frozen comparison plan')
        for name in ['source_policy','source_wrappers','provider','host']:
            plan_key='source' if name=='source_policy' else name
            require(plan['freezes'][plan_key]==manifest['files'][name], 'file differs from frozen comparison plan: '+name)
        require(plan['control_A']['path']==manifest['files']['core_control']['path'], 'wrong authored Core control')
        report['comparison_plan']=dict(path=BASE+'comparison-plan.json',revision=PLAN_PIN,
            git_blob=git('rev-parse',PLAN_PIN+':'+BASE+'comparison-plan.json').decode().strip())
        save()
        # No tokenizer invocation, totals or ratios precede all qualification gates.
        require(metadata.version('tiktoken')=='0.12.0', 'install/review the pinned tiktoken0.12.0 separately; no automatic install')
        import tiktoken
        encodings={name:tiktoken.get_encoding(name) for name in manifest['tokenizer']['encodings']}
        report['tokenizer']=dict(package='tiktoken',version=metadata.version('tiktoken'),encodings=list(encodings),method='encode_ordinary')
        (out/'inputs').mkdir(); texts={}; counts={}
        for name,(path,revision) in PINS.items():
            if name!='host': path=BASE+path
            require(manifest['files'][name]==dict(path=path,revision=revision), 'changed frozen file: '+name)
            raw=git('show',revision+':'+path); texts[name]=raw
            counts[name]=dict(path=path,revision=revision,git_blob=git('rev-parse',revision+':'+path).decode().strip(),**counted(raw,encodings))
            (out/'inputs'/(name+'.vive')).write_bytes(raw)
        raw=texts['core_control']; ends=list(re.finditer(br'^end\n',raw,re.M))
        require(len(ends)==2 and re.findall(br'^proc (\w+) in ',raw,re.M)==[b'core_ordering',b'core_order_count'] and raw.startswith(b'import provider.vive\n'), 'changed frozen component boundaries')
        split=ends[0].end()
        parts={'source_primary_component':('source_policy',0,len(texts['source_policy'])),
               'core_primary_component':('core_control',0,split),
               'core_companion_suffix':('core_control',split,len(raw))}
        components={}
        for name,(file,start,end) in parts.items():
            part=texts[file][start:end]; components[name]=dict(file=file,start_byte=start,end_byte_exclusive=end,**counted(part,encodings))
            (out/'inputs'/(name+'.vive')).write_bytes(part)
        report['files']=counts; report['components']=components
        report['component_boundary_token_delta']={name:counts['core_control']['tokens'][name]-components['core_primary_component']['tokens'][name]-components['core_companion_suffix']['tokens'][name] for name in encodings}
        all_counts={**counts,**components}; scopes={}
        expected_scopes={'actual_primary_load':(['source_policy'],['core_control'],False),
                         'paired_two_entry_actual_files':(['source_policy','source_wrappers'],['core_control'],True),
                         'primary_component_diagnostic':(['source_primary_component'],['core_primary_component'],True)}
        require(set(manifest['scopes'])==set(expected_scopes), 'changed scope inventory')
        for name,(source,core,ratios) in expected_scopes.items():
            spec=manifest['scopes'][name]; require(spec['source_clients']==source and spec['core_clients']==core and spec['ratios'] is ratios, 'changed scope: '+name)
            scenarios=[]
            for encoding in encodings:
                dependency=sum(all_counts[k]['tokens'][encoding] for k in ['provider','host'])
                for n in [1,10,100]:
                    source_client=n*sum(all_counts[k]['tokens'][encoding] for k in source); core_client=n*sum(all_counts[k]['tokens'][encoding] for k in core)
                    row=dict(encoding=encoding,clients=n,shared_dependency_tokens=dependency,
                        source=dict(client_tokens=source_client,total_tokens=source_client+dependency),
                        core=dict(client_tokens=core_client,total_tokens=core_client+dependency))
                    if ratios:
                        ratio=Fraction(row['core']['total_tokens'],row['source']['total_tokens'])
                        row['core_over_source']=dict(numerator=ratio.numerator,denominator=ratio.denominator)
                    scenarios.append(row)
            scopes[name]=dict(note=spec['note'],scenarios=scenarios)
        report['scopes']=scopes
        (out/'manifest.json').write_bytes(manifest_raw); (out/'comparison-plan.json').write_bytes(plan_raw)
        (out/'accountant.py').write_bytes(Path(__file__).read_bytes())
        report.update(status='counted-frozen-authored-files-only',measurements_released=True); save()
        print('Wrote private authored-file accounting; no acceptance, optimal-client, performance or whole-agent result.')
        return 0
    except BaseException as error:
        report.update(status='failed',error=type(error).__name__+': '+str(error)); save()
        if isinstance(error,(KeyboardInterrupt,SystemExit)): raise
        print(str(error),file=sys.stderr); return 1


if __name__=='__main__': raise SystemExit(main())
