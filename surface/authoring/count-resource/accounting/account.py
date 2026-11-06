#!/usr/bin/env python3
"""Count frozen owner/count whole files only after both historical reader gates.

Intended public path: surface/authoring/count-resource/accounting/account.py.
This is a finite source diagnostic, never whole-agent/minimum2x acceptance.
"""
import argparse
from fractions import Fraction
import hashlib
from importlib import metadata
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
HERE = 'surface/authoring/count-resource/'
OWN = HERE+'accounting/account.py'
INVENTORY = HERE+'accounting/inventory.json'
INVENTORY_REV = '9b2b4f1813f1c0ca9bb6fc479db67e365908129e'
ENCODINGS = ('cl100k_base', 'o200k_base')
EXPECTED_LEDGERS = {
    'authored_root': dict(Surface=['S'], Core=['K']),
    'root_and_provider': dict(Surface=['S','P'], Core=['K','P']),
    'native_fixture_authored_inputs': dict(Surface=['S','P','H0','H1'], Core=['K','P','H0','H1']),
    'native_fixture_with_semantic_sidecar': dict(Surface=['S','P','H0','H1','C0','C1'], Core=['K','P','H0','H1','C0','C1']),
}


def require(value, message):
    if not value: raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def same(actual, expected, message):
    require(canonical(actual) == canonical(expected), message)


def decode(raw):
    def fields(rows):
        result = {}
        for key, value in rows:
            require(key not in result, 'duplicate JSON field: '+key); result[key] = value
        return result
    def bad(value): raise ValueError('unexpected JSON number: '+value)
    return json.loads(raw, object_pairs_hook=fields, parse_float=bad, parse_constant=bad)


def git(*args):
    require(args[0] in ('show','rev-parse','ls-tree','status','check-ignore'), 'non-read-only Git request')
    result = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, timeout=30)
    require(result.returncode == 0 and not result.stderr, 'Git input read failed: '+repr(args))
    return result.stdout


def immutable(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{40}', value), 'use a full immutable revision')
    return value


def relative(value):
    require(type(value) is str and value and not value.startswith('/') and
        '..' not in Path(value).parts and Path(value).as_posix() == value, 'noncanonical input path')
    return value


def frozen(row):
    revision, path = immutable(row['revision']), relative(row['path'])
    listing = git('ls-tree', revision, '--', path).decode().strip()
    require(listing == '100644 blob '+row['git_blob']+'\t'+path, 'source is not its selected regular Git blob')
    raw = git('show', revision+':'+path)
    same(len(raw), row['utf8_bytes'], 'whole-file UTF-8 byte inventory changed')
    require(raw.decode('utf-8').encode('utf-8') == raw, 'nonroundtripping source UTF-8')
    return raw


def load_inventory(binding):
    require(type(binding) is str and binding.count(':') == 1, 'use frozen REV:PATH inventory binding')
    revision, path = binding.split(':', 1); immutable(revision)
    same(revision, INVENTORY_REV, 'use the separately reviewed pre-tokenization freeze')
    same(path, INVENTORY, 'wrong inventory path')
    raw = git('show', revision+':'+path)
    value = decode(raw)
    same(value['status'], 'frozen-before-tokenization', 'Root has not frozen this inventory for counting')
    return value, dict(revision=revision, path=path,
        git_blob=git('rev-parse', revision+':'+path).decode().strip())


def validate_sources(value):
    same(value['format'], 'owner-count-complete-source-inventory-1', 'wrong inventory format')
    same(value['encodings'], list(ENCODINGS), 'changed tokenizers')
    same(value['tokenizer'], dict(package='tiktoken', version='0.12.0', method='encode_ordinary per exact UTF-8 file'), 'changed count method')
    same(value['ledgers'], EXPECTED_LEDGERS, 'changed paired scopes/common setup')
    same(sorted(value['components']), ['C0','C1','H0','H1','K','P','S','SDK0','SDK1'], 'missing/extra component')
    same(value['sdk_reproduction_ledger'], ['SDK0','SDK1'], 'SDK headers omitted')
    require(len(value['qualification_union']) == 50, 'qualification-source union must keep all50 versions')
    files, origins, seen = {}, {}, set()
    for name, row in [*value['components'].items(), *[(x['id'],x) for x in value['qualification_union']]]:
        require(name not in files, 'duplicate file role')
        raw = frozen(row); files[name] = raw; origins[name] = row
        if name.startswith('Q'):
            key = (row['path'],row['git_blob'])
            require(key not in seen, 'duplicate qualification path/blob version'); seen.add(key)
    for role in ('S','K','P','H0','H1','C0','C1'):
        require((origins[role]['path'],origins[role]['git_blob']) in seen, 'required source absent from qualification union')
    same(sorted(value['gates']), ['full','negative'], 'missing independent reader gate')
    for name, gate in value['gates'].items():
        frozen(gate['reader'])
        require((gate['reader']['path'],gate['reader']['git_blob']) in seen, 'reader absent from complete qualification source')
        require(re.fullmatch('[0-9a-f]{64}',gate['report_sha256']) and type(gate['report_bytes']) is int
            and gate['report_bytes'] > 0, 'bad immutable raw artifact identity')
    same(re.findall(r'^#include\s+"([^"]+)"', files['SDK0'].decode(), re.M),
         value['include_evidence']['sdk_vive_core_quoted_includes'], 'required SDK include closure changed')
    return files, origins


def tree_fingerprint(root):
    require(root.resolve() == root and root.is_dir() and not root.is_symlink(), 'redirected evidence tree')
    result = {}
    for path in sorted(root.rglob('*')):
        info = path.lstat(); require(path.resolve() == path and not path.is_symlink(), 'redirected evidence member')
        if stat.S_ISDIR(info.st_mode): continue
        require(stat.S_ISREG(info.st_mode), 'nonregular evidence member')
        result[path.relative_to(root).as_posix()] = dict(bytes=info.st_size, mode=stat.S_IMODE(info.st_mode),
            sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    return result


def replay_gate(name, gate, artifacts, origin, out, checkpoint):
    raw = (artifacts/'report.json').read_bytes()
    require(len(raw) == gate['report_bytes'] and hashlib.sha256(raw).hexdigest() == gate['report_sha256'],
            'wrong actual raw receipt: '+name)
    data = decode(raw)
    same((data['source_revision'],data['core_tools_built_from']),
         (gate['source_revision'],gate['core_tools_built_from']), 'historical execution pins changed')
    reader = out/'readers'/name/'reader.py'; reader.parent.mkdir(parents=True)
    reader.write_bytes(frozen(gate['reader']))
    # Both public readers are stdlib/Git only. Rebind only their Git repository
    # root after byte-exact loading; origin and retained artifact paths are explicit.
    bootstrap = ('import importlib.util,json,sys\nfrom pathlib import Path\n'
        's=importlib.util.spec_from_file_location("_frozen_owner_reader",sys.argv[1])\n'
        'm=importlib.util.module_from_spec(s);s.loader.exec_module(m)\n'
        'm.ROOT=Path(sys.argv[2])\n'
        'print(json.dumps(m.audit(Path(sys.argv[3]),Path(sys.argv[4]),Path(sys.argv[5])),sort_keys=True))\n')
    results = []
    for optimized in (False, True):
        row = dict(stage=name+'-reader-'+('optimized' if optimized else 'normal'),
            argv=[sys.executable,'-I','-S','-B', *(['-O'] if optimized else []), '-c', bootstrap,
                str(reader),str(ROOT),str(artifacts/'report.json'),str(artifacts),str(origin)],
            cwd=str(ROOT), timeout=300, outcome='attempted')
        checkpoint(row)
        try:
            p = subprocess.run(row['argv'], cwd=ROOT, capture_output=True, text=True, timeout=300)
        except BaseException as error:
            streams={key:getattr(error,key,'') or '' for key in ('stdout','stderr')}
            streams={key:(raw.decode('utf-8') if isinstance(raw,bytes) else raw) for key,raw in streams.items()}
            row.update(outcome=type(error).__name__,**streams); checkpoint(None); raise
        row.update(outcome='completed', returncode=p.returncode, stdout=p.stdout, stderr=p.stderr); checkpoint(None)
        require(p.returncode == 0 and not p.stderr, 'independent historical reader failed: '+name)
        result = decode(p.stdout); same(result,gate['expected_audit'],'independent audit result differs: '+name)
        results.append(result)
    same(results[0],results[1],'normal/optimized historical interpretations differ')
    return dict(reader=gate['reader'], actual_raw_sha256=gate['report_sha256'], result=results[0])


def fraction(a,b):
    require(type(a) is int and a > 0 and type(b) is int and b > 0, 'nonpositive token total')
    value = Fraction(a,b); return dict(numerator=value.numerator,denominator=value.denominator)


def analyze(inventory, counts):
    ledgers = {}
    scopes = {**inventory['ledgers'], 'derived_expanded_fixture_plus_full_SDK': {
        arm:[*names,*inventory['sdk_reproduction_ledger']]
        for arm,names in inventory['ledgers']['native_fixture_with_semantic_sidecar'].items()}}
    for name, arms in scopes.items():
        common = [x for x in arms['Surface'] if x in arms['Core']]
        rows = {}
        for encoding in ENCODINGS:
            total = lambda names:sum(counts[x][encoding] for x in names)
            B,S,C = total(common),total(arms['Surface']),total(arms['Core'])
            s,c = S-B,C-B
            rows[encoding] = dict(common_setup=B, Surface_root=s, Core_root=c,
                Surface_total=S, Core_total=C, Surface_over_Core=fraction(S,C),
                Core_over_Surface=fraction(C,S), meets_local_source_2x=2*S<=C,
                setup_feasibility=dict(client_margin_C_minus_2S=c-2*s, required_common_B=B,
                    cold_inequality_holds=c-2*s>=B,
                    unchanged_repetition_can_ever_meet_inequality=(c-2*s>0 or B==0 and c-2*s==0)))
        ledgers[name] = dict(files=arms, encodings=rows)
        if name == 'derived_expanded_fixture_plus_full_SDK':
            ledgers[name]['derivation'] = 'Frozen expanded semantic-sidecar fixture plus both complete frozen SDK headers; no new component selection.'
    return dict(ledgers=ledgers,
        SDK_reproduction={e:sum(counts[x][e] for x in inventory['sdk_reproduction_ledger']) for e in ENCODINGS},
        qualification_source_union={e:sum(counts[x['id']][e] for x in inventory['qualification_union']) for e in ENCODINGS},
        whole_agent_gate='open-unmeasured', minimum_2x_acceptance='not-established-by-this-finite-diagnostic',
        reuse='unmeasured; identical-task multiplication is not acceptance',
        disclosure='API/private context tokens, installed tools/system headers, observations/products and private development remain outside these program ledgers as explicitly inventoried.')


def load_counter():
    require(metadata.version('tiktoken') == '0.12.0', 'requires pinned tiktoken0.12.0')
    import tiktoken
    encoders = {name:tiktoken.get_encoding(name) for name in ENCODINGS}
    return lambda name,text:len(encoders[name].encode_ordinary(text))


def save(path, report):
    temporary = path.with_suffix('.next.json')
    require(not temporary.exists() and not temporary.is_symlink(), 'checkpoint collision')
    with temporary.open('x',encoding='utf-8') as stream:
        stream.write(json.dumps(report,indent=2,allow_nan=False)+'\n');stream.flush();os.fsync(stream.fileno())
    temporary.replace(path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--binding',required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--full-artifacts',type=Path,required=True);p.add_argument('--negative-artifacts',type=Path,required=True)
    p.add_argument('--origin-root',type=Path,required=True);args=p.parse_args()
    out=args.out.absolute();require(out.resolve()==out and out.is_relative_to(ROOT/'.local')
        and out!=ROOT/'.local' and not out.exists(),'use a new canonical ignored local directory')
    same(git('check-ignore',out.relative_to(ROOT).as_posix()).decode().strip(),out.relative_to(ROOT).as_posix(),'output not ignored')
    out.mkdir(mode=0o700);report=dict(status='running',measurements_released=False,commands=[],first_failure=None)
    target=out/'report.json';save(target,report)
    try:
        source=git('rev-parse','HEAD').decode().strip();own=git('show',source+':'+OWN)
        require((ROOT/OWN).read_bytes()==own and not git('status','--porcelain','--',OWN),'uncommitted accountant')
        report.update(accountant=dict(revision=source,path=OWN,git_blob=git('rev-parse',source+':'+OWN).decode().strip()))
        inventory,binding=load_inventory(args.binding);files,origins=validate_sources(inventory)
        report.update(binding=binding,stage='historical-qualification',inventory=inventory);save(target,report)
        trees={name:Path(value).absolute() for name,value in dict(full=args.full_artifacts,negative=args.negative_artifacts).items()}
        snapshots={name:tree_fingerprint(path) for name,path in trees.items()}
        def checkpoint(row):
            if row is not None:report['commands'].append(row)
            save(target,report)
        gates={name:replay_gate(name,inventory['gates'][name],trees[name],args.origin_root,out,checkpoint) for name in ('full','negative')}
        full=decode((trees['full']/'report.json').read_bytes())
        exports=[row for row in full['files'] if row['role']=='actual-nativeC-export']
        same(len(exports),inventory['include_evidence']['actual_C_exports'],'actual C product count changed')
        for row in exports:
            same(re.findall(r'^#include\s+([^\n]+)',row['text'],re.M),
                inventory['include_evidence']['each_generated_C_includes'],'actual required C includes changed')
        for name,path in trees.items():same(tree_fingerprint(path),snapshots[name],'evidence changed during reader gates')
        report.update(stage='retaining-exact-inputs',qualification=gates);save(target,report)
        retained={};directory=out/'inputs';directory.mkdir()
        for name,raw in files.items():
            relative_path='inputs/'+name+Path(origins[name]['path']).suffix
            (out/relative_path).write_bytes(raw);retained[name]=relative_path
        # The first tokenizer import is here, after immutable scope/source checks
        # and normal/-O actual raw/artifact audits on both independent readers.
        report['stage']='counting';save(target,report);counter=load_counter()
        cache,counts={},{}
        for name,raw in files.items():
            key=(origins[name]['path'],origins[name]['git_blob'])
            if key not in cache:
                cache[key]={e:counter(e,raw.decode('utf-8')) for e in ENCODINGS}
                require(all(type(n) is int and n>0 for n in cache[key].values()),'invalid tokenizer result')
            counts[name]=cache[key]
        for name,path in trees.items():same(tree_fingerprint(path),snapshots[name],'qualification artifacts changed during counting')
        same(git('rev-parse','HEAD').decode().strip(),source,'HEAD changed during accounting')
        require((ROOT/OWN).read_bytes()==own,'accountant changed during counting')
        report.update(status='passed-qualified-whole-file-source-diagnostic',stage='complete',
            measurements_released=True,sources=origins,retained_inputs=retained,counts=counts,
            tokenizer=inventory['tokenizer'],**analyze(inventory,counts));save(target,report)
    except BaseException as error:
        for key in ('counts','ledgers','SDK_reproduction','qualification_source_union'):report.pop(key,None)
        report.update(status='failed',measurements_released=False,
            first_failure=dict(stage=report.get('stage','preflight'),type=type(error).__name__,message=str(error)))
        save(target,report)
        if isinstance(error,(KeyboardInterrupt,SystemExit)):raise
        print('FAIL:',error,file=sys.stderr);return 1
    print('Qualified whole-file counts saved; whole-agent/minimum2x acceptance remains open.');return 0


if __name__=='__main__':raise SystemExit(main())
