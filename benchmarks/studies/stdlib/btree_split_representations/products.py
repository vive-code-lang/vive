"""Restore the measured split_off source closures and build their actual callers."""
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.public_core import git_files, value_compiler

SOURCE = HERE / 'source'
ACTORS = json.loads((SOURCE / 'sources.json').read_text())
SDK = dict(historical='b793b2c35b8f0437584b40c838c7f783e55595f6',
           flat='df781b61a6d1d8c0b51d50a8087a0037bb59321a',
           before='b5df8260c36f9208b1617c1a51c9fc84aace0bed',
           after='c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd')
KEYS = Path('core/bench/btree-order/keys.vive')
WORKER = Path('core/bench/slice-match/query-only/Worker.lean')
KINDS = ('map-word','map-owner')
MODES = ('pristine','outlined')


def source_tree(args, role):
    spec = ACTORS[role]
    root = args.cache / 'sources' / role
    if (root / 'source.json').is_file():
        return root
    root.mkdir(parents=True, exist_ok=True)
    if spec['parent']:
        parent = source_tree(args, spec['parent'])
        for name in spec['closure']:
            if (parent / name).is_file():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(parent / name, root / name)
    if spec['base_files']:
        git_files(args.repo, spec['public_base'], spec['base_files'], root)
    subprocess.run(['patch','-s','-p1','-i', SOURCE / spec['patch']], cwd=root, check=True)
    (root / 'source.json').write_text(json.dumps(spec) + '\n')
    return root


def issue(args, stage, role, kind):
    out = args.cache / 'products' / stage / role / kind
    if (out / 'build.json').is_file():
        return out
    out.mkdir(parents=True, exist_ok=True)
    commands = []
    def run(command, env=None):
        commands.append(list(map(str, command)))
        job = subprocess.run(command, capture_output=True, env=env)
        if job.returncode:
            raise RuntimeError((commands[-1], job.stderr.decode(errors='replace')))
        return job.stdout
    flags = ['-O3','-std=c11','-march=x86-64-v3','-DVIVE_OBSERVE=0']
    symbol = {'rust':'rust_btree_work','cpp':'cpp_btree_work'}.get(role,'vive_btree_work')
    bound = {'symbol':symbol}
    if role in ACTORS or role == 'released':
        sdk = 'flat' if stage == 'historical' and role == 'flat' else stage
        core = value_compiler(args.repo, SDK[sdk], args.cache / 'tools', args.lake, getattr(args,sdk+'_core'))
        fixture = out / 'input' / KEYS
        if role == 'released':
            fixture.parent.mkdir(parents=True, exist_ok=True)
            git_files(args.repo, SDK[sdk], [str(KEYS)], out / 'input')
            (out / 'input/core/std').symlink_to(core / 'std', target_is_directory=True)
            revision = SDK[sdk]
        else:
            inputs = source_tree(args, role)
            revision = ACTORS[role]['source']
            for name in ACTORS[role]['closure']:
                target = out / 'input' / name
                target.parent.mkdir(parents=True, exist_ok=True)
                text = (inputs / name).read_text()
                if stage == 'after':
                    text = ''.join(line for line in text.splitlines(keepends=True) if line.strip() != 'import storage')
                target.write_text(text)
        if role in ('flat', 'released'):
            if kind == 'map-word':
                with fixture.open('a') as f:
                    f.write('\n' + (SOURCE / 'flat_words.vive').read_text())
            entry = 'word_split_off_map' if kind == 'map-word' else 'split_off_map'
            split = 'btree_split_off'
        else:
            entry = 'paged_split_word_map' if kind == 'map-word' else 'paged_split_owner_map'
            split = 'paged_split_off'
        resolver = core / 'bench/slice-match/query-only/Worker.lean'
        if not resolver.is_file():
            sdk_files = args.cache / 'workers' / sdk
            git_files(args.repo, SDK[sdk], [str(WORKER)], sdk_files)
            resolver = sdk_files / WORKER
        env = dict(os.environ, LEAN_PATH=str(core/'.lake/build/lib/lean'), VIVE_STDLIB=str(core/'std'))
        native = core / '.lake/build/bin/nativeC'
        pristine = run([native,'export',fixture,entry,symbol],env).decode()
        worker = run([args.lean,'--run',resolver,fixture,entry,split],env).decode().strip()
        marked, replacements = re.subn(r'\b'+worker+r'\(', 'xatu_split_region(', pristine)
        if replacements < 3:
            raise ValueError((role, kind, worker, replacements))
        marked = marked.replace('static inline bool xatu_split_region(', '__attribute__((noinline)) bool xatu_split_region(')
        (out/'pristine.c').write_text(pristine)
        (out/'outlined.c').write_text(marked)
        if kind == 'map-owner':
            owner_header = args.cache / 'observer' / 'core/bench/owned-vector/owner_trace.h'
            if not owner_header.exists():
                git_files(args.repo, SDK['after'], ['core/bench/owned-vector/owner_trace.h'], args.cache / 'observer')
            run([args.cc, '-O2', '-std=c11', '-I', core/'runtime', '-I', out, '-I', owner_header.parent,
                 SOURCE/'owner.c', '-o', out/'owner-check'])
        bound.update(issuer=SDK[sdk],source=revision,entry=entry,worker=worker)
    for mode in MODES:
        obj = out / (mode + '.o')
        driver = out / (mode + '-driver.o')
        run([args.cc,*flags,'-DKERNEL='+symbol,'-c',SOURCE/'cost-driver.c','-o',driver])
        if role == 'rust':
            archive = out / (mode+'.a')
            source = out / (mode + '.rs')
            shutil.copyfile(SOURCE / (kind+'-'+mode+'.rs'), source)
            run([args.rustc,'--edition=2021','--cfg','vive_clock','--crate-type','staticlib',
                 '-Copt-level=3','-Cpanic=abort','-Ctarget-cpu=x86-64-v3',
                 '--remap-path-prefix='+str(out)+'/=/tmp/xatu-btree-cost-controls/rust/'+kind+'/',
                 source,'-o',archive])
            run([args.cc,driver,archive,'-pthread','-ldl','-lm','-o',out/('clang-'+mode)])
        elif role == 'cpp':
            defines = (['-DOWNING'] if kind == 'map-owner' else []) + (['-DOUTLINED'] if mode == 'outlined' else [])
            run([args.cxx,'-O3','-std=c++20','-march=x86-64-v3',*defines,'-c',SOURCE/'control.cpp','-o',obj])
            run([args.cxx,driver,obj,'-pthread','-ldl','-lm','-o',out/('clang-'+mode)])
        else:
            run([args.cc,*flags,'-I',core/'runtime','-c',out/(mode+'.c'),'-o',obj])
            run([args.cc,driver,obj,'-pthread','-ldl','-lm','-o',out/('clang-'+mode)])
    (out/'build.json').write_text(json.dumps(dict(**bound,commands=commands),indent=2)+'\n')
    return out
