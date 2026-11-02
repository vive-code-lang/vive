"""Build FFmpeg callback programs from their selected translation unit and checked providers."""
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import NamedTemporaryFile
from urllib.request import urlretrieve

from model import Job
from reservation_products.provider import compile_sources
from reservation_products.sdk import command, configured, link_tool, registered_units


def fate_file(products, relative, url=None):
    path = Path(products.inputs.get('fate', products.cache/'media/fate'))/relative
    if not path.is_file():
        path.parent.mkdir(parents=True, exist_ok=True)
        with NamedTemporaryFile(dir=path.parent, delete=False) as temp:
            partial = Path(temp.name)
        try:
            urlretrieve(url or 'https://fate-suite.ffmpeg.org/'+relative, partial)
            partial.replace(path)
        finally:
            partial.unlink(missing_ok=True)
    return path


def emit(args, project, out, spec):
    out.mkdir(parents=True, exist_ok=True)
    for header in spec['headers']:
        shutil.copy2(project/header, out/Path(header).name)
    root = project/spec['directory']
    for name, exports in spec['groups'].items():
        source = root/name
        pairs = [item for symbol in exports for item in (symbol, 'vive_'+symbol)]
        grants = [item for grant in [name, *spec['grants'].get(name, [])]
                  for item in ('--trust-foreign-module', root/grant)]
        command([args.native_c,'export-many',source,out,*pairs,*grants], project/'core', out/'build.log',
                os.environ | {'VIVE_STDLIB':str(project/'core/std')})
    return compile_sources(args.cc, project/'core/runtime', out, spec)


def build(study, args):
    settings = study.manifest['registration']
    flags = json.loads((study.directory/'configure.json').read_text())
    folder = args.cache/'historical/reservation-products/counter-sdk'/settings['sdk']
    source, sdk = configured(folder, args.archive, args.cc, flags, args.jobs)
    root = study.output(args.cache)
    records = json.loads((study.directory/'providers.json').read_text())
    libraries = {}
    for arm in args.arm or study.manifest['arms']:
        stage = settings['stages'][arm]
        out = root/arm
        out.mkdir(parents=True, exist_ok=True)
        archives, defines = [], ['-fPIC']
        for key in stage['providers']:
            spec = records[key]
            if key not in libraries:
                libraries[key] = emit(args, study.source(args.sources, spec['source']), root/'providers'/key, spec)
            lib = libraries[key]
            archives.append(lib)
            defines.extend(['-DCONFIG_LIBVIVE_'+spec['port'].upper()+'=1', '-I'+str(lib.parent)])
        if 'adapter' in stage:
            key, header, patch = stage['adapter']
            include = out/'include'
            include.mkdir(exist_ok=True)
            shutil.copy2(libraries[key].parent/header, include/header)
            command(['git','apply',study.directory/patch], include, out/'build.log',
                    os.environ | {'GIT_CEILING_DIRECTORIES':str(out)})
            defines.insert(1, '-I'+str(include))
        patches = [study.directory/path if isinstance(path, str) else
                   study.source(args.sources, path['source'])/path['file'] for path in stage['patches']]
        objects = registered_units(sdk, source, out, [settings['component']], patches, defines)
        program = settings['program']
        link_tool(sdk, program, out/(program+'_g'), objects if patches or archives else [], archives,
                  out/'build.log', symbols=True)
        if 'client' in settings:
            client = settings['client']
            c = study.source(args.sources, client['role'])/client['source']
            static = sorted([*sdk.glob('libav*/libav*.a'), *sdk.glob('libsw*/libsw*.a')])
            command([args.cc,'-O2','-I',sdk,'-I',source,c,*objects,*archives,
                     *('-Wl,--wrap='+name for name in client['wrap']),'-Wl,--start-group',*static,
                     '-Wl,--end-group','-lm','-lz','-pthread','-ldl','-o',out/client['name']], out, out/'build.log')
        symbols = subprocess.check_output(['nm','-u',objects[0]], text=True)
        imports = sorted(line.split()[-1] for line in symbols.splitlines() if line.split()[-1].startswith('vive_'))
        (out/'registered.json').write_text(json.dumps({'ffmpeg_revision':'n8.1.1','profile':arm,
            'component':settings['component'],'checked_imports':imports}, indent=2)+'\n')


def native_jobs(cases):
    return [Job(case.name, case.commands, case.observe, case.units, case.unit) for case in cases]
