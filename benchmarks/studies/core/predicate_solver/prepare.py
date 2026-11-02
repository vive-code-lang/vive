"""Link the original marked solver entry to its ordinary compiler objects."""
import json
import lzma
import os
from pathlib import Path
import subprocess

from benchmarks.build import lake_for
from benchmarks.source_patches import apply_patch
from benchmarks.studies.core.methods.phase import lake_command
from benchmarks.studies.core.scoped_copy_observers.products import compiler
from benchmarks.toolchain_sources import archive, build_issuer, issuer_lock, prepare_core, restore_program

HERE = Path(__file__).resolve().parent
PUBLIC = 'ecc84913b5a0ae70dce7a4c86e442deeb3f90e81'
BASE = 'cea48e724c203c2e491000de69fe9cd63ecdcc62'
DIRECT = '0ff2b3eb32b01959843a8679f0d851eb9b9cc435'


def classifier_patch(cache):
    patch = cache/'source/classifier.patch'
    patch.parent.mkdir(parents=True,exist_ok=True)
    with issuer_lock(patch.parent):
        if not patch.exists():
            patch.write_bytes(lzma.decompress((HERE/'classifier/source.patch.xz').read_bytes()))
    return patch


def classifier_source(repo, cache):
    """Restore the genuine compressed classifier's Core source without building it."""
    return prepare_core(repo,cache,DIRECT,base=BASE,patch=classifier_patch(cache))


def issuer(args):
    if args.core:
        return args.core
    if args.family == 'classifier':
        return build_issuer(args.repo,args.cache,DIRECT,args.lake,base=BASE,patch=classifier_patch(args.cache))
    role = 'projected-region' if args.family == 'region' else 'projected-cutoff'
    args.compilers = {}
    return compiler(args,role)[0]


def inputs(args, group):
    tree = args.cache/'inputs'/PUBLIC
    with issuer_lock(tree):
        if not (tree/'core/std').is_dir():
            archive(args.repo,PUBLIC,['core/std'],tree)
        for spec in group.values():
            if 'git' in spec and not (tree/spec['git']).is_file():
                restore_program(args.repo,PUBLIC,spec['git'],tree)
    paths = {}
    for name,spec in group.items():
        if 'git' in spec:
            paths[name] = tree/spec['git']
        else:
            fixture = spec['fixture'] if args.full else spec.get('panel_fixture',spec['fixture'])
            paths[name] = HERE/fixture
    return paths,tree/'core/std'


def actor(args, core):
    folder = args.cache/'actors'/args.family
    if not args.full:
        folder = folder/'panel'
    folder.mkdir(parents=True,exist_ok=True)
    executable = folder/'solver'
    source = HERE/args.family/'Solver.lean'
    marker = HERE / ('profile.c' if args.full else 'panel.c')
    patch = HERE/args.family/'panel.patch'
    lake = lake_for(core,args.lake)
    with issuer_lock(folder):
        inputs = [source,marker,core/'.lake/build/bin/nativeC']
        if not args.full:
            inputs.append(patch)
        selection = {'core':str(core.resolve()),'lake':args.lake,'cc':args.cc,
                     'inputs':{str(path):path.stat().st_mtime_ns for path in inputs}}
        receipt = folder/'commands.json'
        if executable.is_file() and receipt.is_file() and json.loads(receipt.read_text())['selection']==selection:
            return executable
        if not args.full:
            panel = folder/'source'
            panel.mkdir(exist_ok=True)
            (panel/source.name).write_bytes(source.read_bytes())
            apply_patch(panel,patch.read_bytes())
            source = panel/source.name
        generated, driver, marks = (folder/name for name in ('Solver.c','Solver.o','profile.o'))
        prefix = Path(subprocess.check_output([lake,'env','lean','--print-prefix'],cwd=core,text=True).strip())
        compile_driver = lake_command(core/'.lake/build/ir/NativeMain.c.o.export.trace')
        compile_driver[0] = args.cc
        for i,arg in enumerate(compile_driver):
            if arg.endswith('/NativeMain.c'):
                compile_driver[i] = str(generated)
            elif arg.endswith('/NativeMain.c.o.export'):
                compile_driver[i] = str(driver)
        link = lake_command(core/'.lake/build/bin/nativeC.trace')
        link[0] = args.cc
        link[link.index('-o')+1] = str(executable)
        main = next(i for i,arg in enumerate(link) if arg.endswith('/NativeMain.c.o.export'))
        link[main] = str(driver)
        link.insert(3,str(marks))
        commands = [[lake,'env','lean','-R',source.parent,'-c',generated,source],compile_driver,
                    [args.cc,'-O3','-I',prefix/'include','-c',marker,'-o',marks],link]
        env = os.environ.copy()
        if os.path.dirname(lake):
            env['PATH'] = str(Path(lake).parent)+os.pathsep+env['PATH']
        for command in commands:
            subprocess.run(command,cwd=core,env=env,check=True)
        receipt.write_text(json.dumps({'selection':selection,'argv':[list(map(str,c)) for c in commands]},indent=2)+'\n')
    return executable
