"""Rebuild and profile the registered subtitle operations used by the original clients."""
import json
from pathlib import Path
import subprocess

from reservation_products.counter_build import fate_file, native_jobs
from reservation_products.guest import Case, CLIENT, Region
from reservation_products.prepare import issuer_lock
from reservation_products.provider import checked_archive
from reservation_products.sdk import command, configured, registered_units

HERE = Path(__file__).resolve().parent
TOGGLED = Region('client-selected codec or service calls', ('--instr-atstart=no', '--collect-atstart=no'))
FLAGS = ['--disable-autodetect', '--disable-everything', '--disable-doc', '--disable-debug',
         '--disable-ffplay', '--enable-pic', '--enable-protocol=file,pipe',
         '--enable-demuxer=mov,srt,webvtt,sami,ass', '--enable-muxer=mov,srt,webvtt,ass',
         '--enable-decoder=ass,ssa,sami,srt,subrip,text,webvtt,movtext',
         '--enable-encoder=ass,ssa,srt,subrip,text,webvtt,movtext']


def provider(study, args, role):
    spec = study.manifest['sources'][role]
    compiler = study.manifest['sources']['compiler']['issuer']
    name = Path(spec['shared']).name
    out = args.cache/'historical/reservation-products/subtitle-providers'/compiler/name
    out.parent.mkdir(parents=True, exist_ok=True)
    with issuer_lock(out):
        record = out/'archive.json'
        if record.exists():
            return out/json.loads(record.read_text())['archive']
        project = study.source(args.sources, role)
        runtime = project/'core/runtime' if spec.get('runtime') == 'source' else args.core/'runtime'
        archive = checked_archive(args, project, out, spec['port'], runtime=runtime)
        record.write_text(json.dumps({'archive': archive.name})+'\n')
        return archive


def build(study, args):
    settings = study.manifest['registration']
    home = args.cache/'historical/reservation-products/subtitle-sdk'
    upstream, sdk = configured(home, args.archive, args.cc, FLAGS, args.jobs)
    root = study.output(args.cache)
    libraries = {}
    for arm in args.arm or study.manifest['arms']:
        out = root/arm
        out.mkdir(parents=True, exist_ok=True)
        for client, groups in settings['profiles'][arm].items():
            objects, archives = [], []
            for index, group in enumerate(groups):
                flags = []
                for role in group.get('providers', []):
                    port = study.manifest['sources'][role]['port']
                    if role not in libraries:
                        libraries[role] = provider(study, args, role)
                    archive = libraries[role]
                    if archive not in archives:
                        archives.append(archive)
                    flags.extend(['-DCONFIG_LIBVIVE_'+port.upper()+'=1', '-I'+str(archive.parent)])
                if 'include' in group:
                    flags.insert(0, '-I'+str(study.directory/group['include']))
                units = out/'objects'/client/str(index)
                patches = [study.directory/name for name in group.get('patches', [])]
                objects.extend(registered_units(sdk, upstream, units, group['units'], patches, flags))
            c = settings['clients'][client]
            static = sorted([*sdk.glob('libav*/libav*.a'), *sdk.glob('libsw*/libsw*.a')])
            command([args.cc, '-O2', '-I', sdk, '-I', upstream, HERE/'clients'/c['file'], *objects, *archives,
                     *('-Wl,--wrap='+name for name in c.get('wrap', [])), '-Wl,--start-group', *static,
                     '-Wl,--end-group', '-lm', '-lz', '-pthread', '-ldl', '-o', out/client], out, out/'build.log')
            imports = {}
            for obj in objects:
                symbols = subprocess.check_output(['nm', '-u', obj], text=True)
                imports[obj.name] = sorted(row.split()[-1] for row in symbols.splitlines()
                                           if row.split()[-1].startswith('vive_'))
            (out/(client+'-imports.json')).write_text(json.dumps(imports, indent=2)+'\n')
        (out/'registered.json').write_text(json.dumps({'ffmpeg_revision':'n8.1.1', 'profile':arm,
            'core_revision':(study.source(args.sources, study.manifest['compiler'])/'revision').read_text().strip()})+'\n')


def media(products, item):
    name = item['file']
    if name in products.inputs:
        return Path(products.inputs[name])
    if 'media' in products.inputs:
        return Path(products.inputs['media'])/name
    return fate_file(products, item['fate'], item.get('url'))


def guest_cases(study, products, work, requested=None):
    wanted = products.requested_jobs if requested is None else requested
    rows = json.loads((study.directory/'cases.json').read_text())
    original = next(((origin, Path(products.inputs['original-'+origin]))
                     for origin in ('official', 'git') if 'original-'+origin in products.inputs), None)
    result = []
    for item in rows:
        if wanted and item['name'] not in wanted:
            continue
        if original:
            origin, root = original
            clients = study.manifest['original_clients'][origin]
            film = root/item['original_file']
            programs = {arm: root/clients[arm][item['client']] for arm in item['controls']}
        else:
            film = media(products, item)
            relative = study.output(products.cache).relative_to(products.cache)
            programs = {arm: products.exe(arm, relative/arm/item['client']) for arm in item['controls']}
        commands = {arm: [program, film, *item['args']] for arm, program in programs.items()}
        cohorts = {arm: row['cohort'] for arm, row in item['controls'].items()}
        expected = {arm: row['outputs'] for arm, row in item['controls'].items()}
        result.append(Case(item['name'], commands, TOGGLED if item['toggled'] else CLIENT,
                           item['units'], item['unit'], cohorts=cohorts, recorded_outputs=expected))
    return result


def jobs(study, products, work):
    return native_jobs(guest_cases(study, products, work, products.requested_jobs or study.manifest['default_jobs']))
