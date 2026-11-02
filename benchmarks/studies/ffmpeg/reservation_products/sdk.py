"""Compile and relink individual FFmpeg registrations against one configured source SDK."""
import fcntl
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tarfile
import tempfile


def command(args, cwd, log, env=None):
    with log.open('ab') as output:
        result = subprocess.run([str(a) for a in args], cwd=cwd, stdout=output,
                                stderr=subprocess.STDOUT, env=env)
    if result.returncode:
        raise RuntimeError(f'{args[0]} failed in {cwd}\n{log.read_text(errors="replace")[-3500:]}')


def configured(folder, archive, cc, flags, jobs):
    source, build = folder/'source', folder/'build'
    folder.mkdir(parents=True, exist_ok=True)
    with (folder/'build.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not source.is_dir():
            with tempfile.TemporaryDirectory(dir=folder) as temp, tarfile.open(archive) as bundle:
                bundle.extractall(temp, filter='data')
                next(Path(temp).iterdir()).rename(source)
        build.mkdir(exist_ok=True)
        if not (build/'config.h').is_file():
            command([source/'configure', '--cc='+cc, *flags], build, folder/'build.log')
        command(['make', '-j'+str(jobs), 'ffmpeg', 'ffprobe'], build, folder/'build.log')
    return source, build


def recipe(build, target, dependency):
    plan = subprocess.check_output(['make', '--no-print-directory', '-snW', dependency, 'V=1', target],
                                   cwd=build, text=True)
    return shlex.split(next(line for line in plan.splitlines() if ' -o '+target+' ' in line))


def compile_unit(build, upstream, overlay, relative, obj, flags, log):
    original = 'src/'+relative+'.c'
    argv = recipe(build, relative+'.o', original)
    argv[argv.index(original)] = overlay/(relative+'.c')
    obj.parent.mkdir(parents=True, exist_ok=True)
    for flag, value in (('-o', obj), ('-MT', obj), ('-MF', obj.with_suffix('.d'))):
        argv[argv.index(flag)+1] = value
    argv[1:1] = [*flags, '-I'+str(upstream/Path(relative).parent)]
    command(argv, build, log)


def registered_units(build, upstream, out, components, patches, flags):
    overlay = out/'source'
    for name in components:
        source = Path(name+'.c')
        (overlay/source.parent).mkdir(parents=True, exist_ok=True)
        shutil.copy2(upstream/source, overlay/source)
    for patch in patches:
        command(['git', 'apply', '--whitespace=nowarn', *('--include='+name+'.c' for name in components), patch],
                overlay, out/'build.log', os.environ | {'GIT_CEILING_DIRECTORIES': str(overlay.parent)})
    objects = []
    for name in components:
        obj = out/'components'/(name+'.o')
        compile_unit(build, upstream, overlay, name, obj, flags, out/'build.log')
        objects.append(obj)
    return objects


def link_tool(build, name, dest, objects, archives, log, *, symbols=False):
    target = name+'_g'
    if not objects:
        shutil.copy2(build/(target if symbols else name), dest)
        return
    argv = recipe(build, target, 'fftools/'+name+'.o')
    argv[argv.index('-o')+1] = dest
    argv[1:1] = [*objects, *archives]
    command(argv, build, log)
    if not symbols:
        command(['strip', dest], build, log)
