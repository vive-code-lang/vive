"""Build a historical registered filter from its original provider and upstream member."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from benchmarks.source_patches import apply_patch, source_cache
from reservation_products.filters.build import command, make_recipe, sdk, source_tree


def compile_provider(study, args, spec, actor, dest):
    staged = study.source(args.sources, actor['source'])
    core, native = args.core, args.native_c
    if 'compiler' in actor:
        from reservation_products.prepare import issuer_lock
        target = study.source(args.sources, actor['compiler'])
        core = target/'core'
        native = core/'.lake/build/bin/nativeC'
        with issuer_lock(target):
            if not native.is_file():
                command([args.tools.get('lake', 'lake'), 'build', 'nativeC'], cwd=core)
    project = dest/'project'
    shutil.copytree(staged/'ports', project/'ports', dirs_exist_ok=True)
    for name in ('std', 'runtime'):
        if (core/name).is_dir():
            shutil.copytree(core/name, project/'core'/name, dirs_exist_ok=True)
    if (staged/'core').is_dir():
        shutil.copytree(staged/'core', project/'core', dirs_exist_ok=True)
    if actor.get('compiler_runtime'):
        shutil.copytree(core/'runtime', project/'core/runtime', dirs_exist_ok=True)
    for patch in actor.get('project_patches',[]):
        apply_patch(project, study.directory / patch, '--whitespace=nowarn')
    package = project/'ports/ffmpeg'/spec['package']
    if not actor.get('provider'):
        return project, package, None
    out = dest/'provider'
    script = ('from importlib import import_module; from pathlib import Path; import sys; '
              'sys.path.insert(0,sys.argv[1]); '
              'args={"native":Path(sys.argv[4]),"cc":sys.argv[5],"core":Path(sys.argv[6]),'
              '"runtime":Path(sys.argv[6])/"runtime"}; '
              'import_module(sys.argv[2]).library(Path(sys.argv[3]),*(args[k] for k in sys.argv[7:]))')
    order = spec.get('provider_arguments', ['native','cc','runtime'])
    command([sys.executable, '-I', '-c', script, project/'ports/ffmpeg', spec['module'], out,
             native, args.cc, project/'core', *order], env=os.environ|{'VIVE_STDLIB':str(project/'core/std')})
    return project, package, out


def member_paths(spec, patches):
    files = {p+'.c' for p in spec['members']}
    files.update(p+'.asm' for p in spec.get('asm_members', []))
    for patch in patches:
        files.update(line[6:].split('\t')[0] for line in patch.read_text().splitlines()
                     if line.startswith('+++ b/') and line[6:].endswith(('.c','.h','.inc','.asm')))
    return sorted(files)


def product_directory(study, sources, dest):
    spec = study.manifest['registered']
    actor = spec['actors'].get(dest.name)
    if actor is None:
        return dest
    package = dest/'project/ports/ffmpeg'/spec['package']
    patches = [package/name for name in actor['patches'] if (package/name).is_file()]
    flags = ['--include=' + name for name in member_paths(spec, patches)]
    return source_cache(dest, 'registered', [(dest/'upstream', patch, *flags) for patch in patches])


def patched_members(spec, actor, source, package, project, dest):
    patches = [package/p for p in actor['patches']]
    files = member_paths(spec, patches)
    for path in files:
        if (source/path).is_file():
            (dest/path).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source/path, dest/path)
        elif (dest/path).is_file():
            (dest/path).unlink()
    for patch in patches:
        apply_patch(dest, patch, '--whitespace=nowarn', *['--include=' + p for p in files])


def build_actor(study, args, root, origin, name, actor):
    spec = study.manifest['registered']
    dest = product_directory(study, args.sources, study.output(args.cache)/origin/name)
    dest.mkdir(parents=True,exist_ok=True)
    project, package, provider = compile_provider(study,args,spec,actor,dest)
    source = source_tree(root)
    overlay = dest/'upstream'
    overlay.mkdir(exist_ok=True)
    patched_members(spec,actor,source,package,project,overlay)
    for patch in actor.get('member_patches',[]):
        apply_patch(overlay, study.directory / patch, '--whitespace=nowarn')
    objects, recipes = [], {}
    for member in spec['members']:
        path = member+'.c'
        argv = make_recipe(root,member+'.o',('src/' if (root/'src').is_dir() else '')+path,' -c ')
        argv[0] = str(args.cc)
        argv[next(i for i,v in enumerate(argv) if v.endswith(path))] = str(overlay/path)
        obj = dest/(Path(member).name+'.o')
        argv[argv.index('-o')+1] = str(obj)
        if '-MF' in argv:
            argv[argv.index('-MF')+1] = str(obj.with_suffix('.d'))
        flags = ['-I'+str(overlay),'-I'+str(overlay/Path(member).parent),'-I'+str(source/Path(member).parent),
                 '-I'+str(source/'libavutil'),'-I'+str(source/'libavfilter')]
        flags += ['-D'+key+'='+str(value) for key,value in actor.get('defines',{}).items()]
        if provider:
            flags += ['-I'+str(provider/'include'),'-I'+str(provider)]
        argv[1:1] = flags
        argv.extend(actor.get('cflags',[]))
        command(argv,cwd=root)
        recipes[member] = argv
        objects.append(str(obj))
    for member in spec.get('asm_members', []):
        path = member+'.asm'
        argv = make_recipe(root,member+'.o',('src/' if (root/'src').is_dir() else '')+path,' -o '+member+'.o ')
        obj = dest/(Path(member).name+'_asm.o')
        argv[argv.index('-o')+1] = str(obj)
        if '-MD' in argv:
            argv[argv.index('-MD')+1] = str(obj.with_suffix('.d'))
        argv[next(i for i,v in enumerate(argv) if v.endswith(path))] = str(overlay/path)
        command(argv,cwd=root)
        recipes[member+'.asm'] = argv
        objects.append(str(obj))
    link = make_recipe(root,'ffmpeg_g','libavfilter/libavfilter.a',' -o ffmpeg_g ')
    link[0] = str(args.cc)
    for path in actor.get('link_sources', []):
        obj = dest/(Path(path).stem+'.o')
        command([args.cc,'-O3','-fPIC','-c',study.directory/path,'-o',obj])
        objects.append(str(obj))
    link[1:1] = objects
    link.extend(actor.get('link_flags', []))
    if provider:
        link.extend(str(p) for p in sorted(provider.glob('libvive_*.a')))
    for target, definition in spec['clients'].items():
        cmd = link.copy()
        if target != 'ffmpeg':
            cmd = [v for v in cmd if not (v.startswith('fftools/') and v.endswith('.o'))]
            client = dest/(target+'.o')
            command([args.cc,'-O2','-D_GNU_SOURCE','-std=c17',*definition.get('flags',[]),
                     '-I'+str(study.directory.parent),'-I'+str(root),'-I'+str(source),
                     '-c',study.directory/definition['file'],'-o',client])
            cmd[1:1] = [str(client)]
            cmd.extend(definition.get('link_flags',[]))
        cmd[cmd.index('-o')+1] = str(dest/target)
        command(cmd,cwd=root)
        recipes[target] = cmd
    (dest/'build.json').write_text(json.dumps({'origin':origin,'actor':name,'provider':actor['source'],
                                              'sdk':str(root),'commands':recipes},indent=2)+'\n')


def build(study,args):
    for origin in ('git','official'):
        selected = [(name,actor) for name,actor in study.manifest['registered']['actors'].items()
                    if not args.arm or name in args.arm or origin+'-'+name in args.arm]
        if selected:
            root = sdk(args,origin)
            for name,actor in selected:
                build_actor(study,args,root,origin,name,actor)
