#!/usr/bin/env python3
"""Pinned, isolated full-application baselines and conservative symbol attribution."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import tomllib
from artifacts import inspect_elf

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / '.research-cache'
OUT = ROOT / 'experiments/out/defra-baseline'
PINS = {'rust': '53981f6b4b1b73bdcb5acfa793e49c1aeca01b14',
        'go': 'a19570c8200a4e4d98fb572183157e828379cb98'}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def attribution(path, language, destination):
    command = ['nm', '-C', '-S', '--defined-only', str(path)]
    result = subprocess.run(command, capture_output=True, text=True, check=True)
    destination.write_text(result.stdout)
    symbols = []
    for line in result.stdout.splitlines():
        match = re.match(r'^([0-9a-f]+)\s+([0-9a-f]+)\s+([tTwW])\s+(.+)$', line)
        if not match:
            continue
        start, size = int(match[1], 16), int(match[2], 16)
        if not size:
            continue
        name = match[4]
        if language == 'rust' or '::' in name:
            crate = re.search(r'([A-Za-z_][A-Za-z_0-9]*)::', name)
            owner = crate[1] if crate else 'native-or-unclassified'
            if language=='go':owner='native-prefix/'+owner
        else:
            last = name.rfind('/')
            owner = name[:last+1] + name[last+1:].split('.')[0] if '.' in name[last+1:] else 'native-or-unclassified'
        symbols.append((start, size, owner, name))
    groups = {}
    covered_end = 0
    unique = 0
    for start, size, owner, name in sorted(symbols, key=lambda row: (row[0], -row[1], row[3])):
        # Count the union, assigning overlapping aliases deterministically.
        contribution = max(0, start + size - max(start, covered_end))
        covered_end = max(covered_end, start + size)
        unique += contribution
        group = groups.setdefault(owner, dict(owner=owner, unique_text_bytes=0, symbols=0))
        group['unique_text_bytes'] += contribution
        group['symbols'] += 1
    return dict(command=command, raw_sha256=digest(destination), unique_symbol_bytes=unique,
                groups=sorted((row for row in groups.values() if row['unique_text_bytes']), key=lambda row: -row['unique_text_bytes']),
                largest_symbols=[dict(bytes=size, owner=owner, symbol=name) for _, size, owner, name in sorted(symbols, key=lambda row: -row[1])[:100]],
                limitation='Symbol-prefix attribution, not causal dependency cost. Generic wrappers, inlining, LTO, aliases and unidentified code limit per-crate interpretation.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('language', choices=['rust', 'go'])
    parser.add_argument('--build', action='store_true')
    parser.add_argument('--resume', action='store_true', help='Preserve failed attempts and reuse passed steps')
    parser.add_argument('--full', action='store_true', help='Also build Rust CLI release-full and default FFI; separate capability bundles')
    args = parser.parse_args()
    source = CACHE / f'defradb-{args.language}-baseline'
    pin = PINS[args.language]
    assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=source, text=True).strip() == pin
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--untracked-files=no'], cwd=source, text=True).strip(), 'Pinned checkout has tracked edits'
    OUT.mkdir(parents=True, exist_ok=True)
    logs = OUT / 'logs'; logs.mkdir(exist_ok=True)
    record_file = ROOT / f'docs/vive/results/defra-baseline-{args.language}.json'
    record = dict(repository=f'sourcenetwork/defradb{ ".rs" if args.language == "rust" else ""}',
                  commit=pin, source_directory=str(source.relative_to(ROOT)), status='inventory',
                  artifacts=[], steps=[], full_parity='unrun', recorded_at=datetime.now(timezone.utc).isoformat())
    if args.resume and record_file.exists():
        record=json.loads(record_file.read_text())
        assert record['commit']==pin
    def save():
        record_file.write_text(json.dumps(record, indent=2) + '\n')
    def step(name, command, cwd=source, environment=None, required=True):
        previous=[s for s in record['steps'] if s['name']==name]
        if args.resume and any(s['status']=='passed' for s in previous):
            print('REUSE '+args.language+': '+name,flush=True)
            return next(s for s in previous if s['status']=='passed')
        env = os.environ.copy(); env.update(environment or {})
        suffix=('-'+str(len(previous)+1)) if previous else ''
        log = logs / (args.language + '-' + name + suffix + '.log')
        item = dict(name=name, command=[str(value) for value in command], cwd=str(cwd.relative_to(ROOT)), environment=environment or {}, status='running', log=str(log.relative_to(ROOT)))
        record['steps'].append(item); record['status']='running'; save()
        print('START ' + args.language + ': ' + name, flush=True)
        started=time.perf_counter()
        with log.open('w') as stream:
            result=subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
        item.update(status='passed' if result.returncode==0 else 'failed', exit_code=result.returncode,
                    wall_seconds=time.perf_counter()-started, log_sha256=digest(log))
        if result.returncode:
            item['failure_tail']=log.read_text(errors='replace').splitlines()[-25:]
        save(); print(item['status'].upper() + ' ' + name, flush=True)
        if result.returncode and required:
            record['status']='build-failed'; save()
            raise SystemExit(f'{name} failed; see {log}')
        return item
    def artifact(name, path, capabilities):
        target=OUT/path.name if path.parent != OUT else path
        if path != target and not (args.resume and target.exists()): shutil.copy2(path, target)
        info=inspect_elf(target)
        existing=next((a for a in record['artifacts'] if a['name']==name),None)
        if existing:
            assert existing['elf']['sha256']==info['sha256'], 'Retained artifact changed; start a fresh baseline'
            return existing,target
        item=dict(name=name, path=str(target.relative_to(ROOT)), capabilities=capabilities, elf=info)
        record['artifacts'].append(item); save()
        return item, target
    if args.language == 'rust':
        manifest=tomllib.loads((source/'Cargo.toml').read_text())
        cli=tomllib.loads((source/'crates/cli/Cargo.toml').read_text())
        ffi=tomllib.loads((source/'crates/ffi/Cargo.toml').read_text())
        lens=tomllib.loads((source/'crates/lens/Cargo.toml').read_text())
        record['inventory']=dict(msrv=manifest['workspace']['package']['rust-version'], release_profile=manifest['profile']['release'],
                                 cli_features=cli['features'], ffi_features=ffi['features'], lens_wasmtime=lens['dependencies']['wasmtime'],
                                 locked_runtime_versions={p['name']:p['version'] for p in tomllib.loads((source/'Cargo.lock').read_text())['package'] if p['name'] in ['wasmtime','cranelift-codegen','regalloc2']},
                                 cargo_lock_sha256=digest(source/'Cargo.lock'), manifest_sha256=digest(source/'Cargo.toml'))
        base=['cargo','+1.98.0']; env={'CARGO_BUILD_JOBS':'2','GIT_CONFIG_GLOBAL':'/dev/null','GIT_TERMINAL_PROMPT':'0'}
        save()
        if not args.build:return
        step('toolchain',['rustc','+1.98.0','--version'])
        step('cli-default',base+['build','--release','--locked','-p','cli','--bin','defra'], environment=env)
        raw=source/'target/release/defra'
        shipping=OUT/'rust-cli-default'
        if not (args.resume and shipping.exists()):shutil.copy2(raw,shipping)
        item,_=artifact('Rust upstream release CLI',shipping,'CLI default features; libp2p + Lens, without optional Vera/Orbis/Postgres')
        step('cli-smoke',[str(shipping),'--help'])
        # Keep all codegen settings; restore symbols for attribution only.
        step('cli-symbols',base+['rustc','--release','--locked','-p','cli','--bin','defra','--','-C','strip=none'], environment=env)
        symbols=OUT/'rust-cli-symbols'
        if not (args.resume and symbols.exists()):shutil.copy2(raw,symbols)
        original=inspect_elf(shipping);diagnostic=inspect_elf(symbols)
        def code_hashes(path, info):
            data=path.read_bytes()
            return {s['name']:hashlib.sha256(data[s['offset']:s['offset']+s['bytes']]).hexdigest() for s in info['sections'] if s['flags']&4}
        same=code_hashes(shipping,original)==code_hashes(symbols,diagnostic)
        record['diagnostic_code_identity']=same
        item['symbol_attribution']=attribution(symbols,'rust',logs/'rust-cli-symbols.nm')
        item['symbol_attribution']['executable_sections_identical_to_shipping']=same
        save()
        if args.full:
            step('cli-release-full',base+['build','--release','--locked','-p','cli','--bin','defra','--features','release-full'],environment=env)
            full=OUT/'rust-cli-release-full'
            if not (args.resume and full.exists()):shutil.copy2(raw,full)
            artifact('Rust release-full CLI',full,'CLI default + Postgres + Vera + Orbis; separate from default CLI')
            step('full-cli-smoke',[str(full),'--help'])
            step('ffi-default',base+['build','--release','--locked','-p','ffi','--lib'],environment=env)
            artifact('Rust full FFI shared library',source/'target/release/libffi.so','Default FFI: native + Wasmtime + Vera + libp2p; not comparable to CLI bytes')
        step('crdt-tests',base+['test','--release','--locked','-p','crdt','--lib'],environment=env)
    else:
        record['inventory']=dict(go_mod_sha256=digest(source/'go.mod'),go_sum_sha256=digest(source/'go.sum'),
                                 go_directive=re.search(r'^go (.+)$',(source/'go.mod').read_text(),re.M)[1], build='Upstream make build, no added capability tags')
        save()
        if not args.build:return
        env={'GOTOOLCHAIN':'go1.26.10','GOMAXPROCS':'2','GOFLAGS':'-p=2','GIT_CONFIG_GLOBAL':'/dev/null','GIT_TERMINAL_PROMPT':'0'}
        step('toolchain',['go','version'],environment=env)
        target=OUT/'go-cli-default'
        step('cli-default',['make','build','path='+str(target),'VERSION_GITRELEASE=baseline-'+pin[:12]],environment=env)
        item,_=artifact('Go upstream make CLI',target,'Default upstream Go CLI; parity against Rust bundles unrun')
        step('cli-smoke',[str(target),'--help'],environment=env)
        item['symbol_attribution']=attribution(target,'go',logs/'go-cli-symbols.nm');save()
        stripped=OUT/'go-cli-stripped'
        step('strip-control',['strip','--strip-all','-o',str(stripped),str(target)],environment=env)
        artifact('Go CLI stripped control',stripped,'Same capabilities as default CLI; debug/symbol metadata omitted')
        step('stripped-smoke',[str(stripped),'--help'],environment=env)
        step('crdt-unit-tests',['go','test','-json','./internal/core/crdt','-count=1'],environment=env)
    record['status']='builds-and-smoke-passed'
    record['tracked_source_edits']=subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=source,text=True).strip()
    assert not record['tracked_source_edits'], 'Pinned tracked sources changed during the build'
    record['limitations']=['Help smoke tests do not establish integration or feature parity',
                            'No candidate full database exists; no language-related deployment reduction is claimed',
                            'Dynamic libraries and external assets must be counted for complete installed footprint',
                            'Build wall time includes dependency resolution/cache differences and is not a compiler benchmark']
    save();print('REPORT '+str(record_file.relative_to(ROOT)),flush=True)


if __name__=='__main__':main()
