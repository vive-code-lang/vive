"""Link identical public GIF sources emitted by the two Core compilers into real registrations."""
import json
import os
from pathlib import Path
import subprocess
import sys

from reservation_products.gif import formats, media, receiver
from reservation_products.gif.build import COMPONENTS, sdk
from reservation_products.prepare import source_exporter
from reservation_products.sdk import command, link_tool, registered_units

HERE = Path(__file__).resolve().parent
GIF = HERE.parent
PORTS = ('lzw', 'gif_images', 'gif_demux', 'gif_mux')


def library(study, args, project, arm, compiler, port, out):
    runtime = study.source(args.sources, arm)/'core/runtime'
    out.mkdir(parents=True, exist_ok=True)
    env = os.environ | {'PYTHONPATH':str(project/'ports/ffmpeg'), 'VIVE_STDLIB':str(project/'core/std')}
    if arm == 'before':
        env['VIVE_BENCH_BEFORE_NATIVE'] = str(compiler)
        compiler = HERE/'storage-export'
    script = (f'from {port}.build import library\nfrom pathlib import Path\nimport sys\n'
              'library(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))')
    command([sys.executable, '-c', script, out, compiler, args.cc, runtime], project/'core', out/'build.log', env)
    return out/('libvive_'+port+'.a')


def clients(cc, source, built, out, objects, archives):
    names = [name for port in PORTS for name in COMPONENTS[port]]
    by_name = dict(zip(names, objects))
    for component in ('lzw','images','demux','mux'):
        folder = out/component
        folder.mkdir(exist_ok=True)
        for program in ('ffmpeg','ffprobe'):
            path = folder/program
            if not path.exists():
                path.symlink_to('../'+program)
        if component == 'lzw':
            dictionary = [by_name[name] for name in COMPONENTS['lzw']]
            provider = [archives[0]] if archives else []
            command([cc, '-shared','-Wl,-Bsymbolic','-Wl,-z,defs','-o',folder/'codec.so',
                     *dictionary,*provider,built/'libavutil/libavutil.a','-lm','-pthread','-ldl'], built, out/'build.log')
            command([cc,'-O3',GIF/'lzw/bench.c','-ldl','-o',folder/'bench'], built, out/'build.log')
        else:
            client = GIF/('lifecycle' if component=='images' else component)/'bench.c'
            command([cc,'-O3','-I',source,'-I',built,client,*objects,*archives,built/'libavformat/libavformat.a',
                     built/'libavcodec/libavcodec.a',built/'libavutil/libavutil.a','-lm','-pthread','-ldl',
                     '-o',folder/'bench'], built, out/'build.log')


def build(study, args):
    project = study.source(args.sources, 'public')
    source, built = sdk(args, True)
    names = [name for port in PORTS for name in COMPONENTS[port]]
    for arm in args.arm or study.manifest['arms']:
        out = study.output(args.cache)/arm
        out.mkdir(parents=True, exist_ok=True)
        if arm == 'stock':
            archives, patches, flags = [], [], ['-fPIC']
        else:
            compiler = args.tools.get(arm) or source_exporter(study, args, arm)
            archives = [library(study, args, project, arm, compiler, port, out/'providers'/port) for port in PORTS]
            patches = [project/'ports/ffmpeg'/port/'ffmpeg.patch' for port in PORTS]
            flags = ['-fPIC', *(flag for port in PORTS for flag in ('-DCONFIG_LIBVIVE_'+port.upper()+'=1',
                                                                    '-I'+str(out/'providers'/port)))]
        objects = registered_units(built, source, out, names, patches, flags)
        for tool in ('ffmpeg','ffprobe'):
            link_tool(built, tool, out/tool, objects if archives else [], archives, out/'build.log')
        clients(args.cc, source, built, out, objects, archives)
        (out/'registered.json').write_text(json.dumps({'ffmpeg_revision':'n8.1.1','profile':arm,
            'public_ports':study.manifest['sources']['public']['revision'],
            'core_revision':(study.source(args.sources,arm)/'revision').read_text().strip() if archives else None,
            'components':names,'exports':sum(len(subprocess.check_output(['ar','t',archive]).splitlines())
                                           for archive in archives)})+'\n')
    media.prepare(study,args)


def jobs(study, products, work):
    programs = {arm:study.exe(products, arm) for arm in study.manifest['arms']}
    def tools(component):
        return {arm:exe.parent/component/'ffmpeg' for arm,exe in programs.items()}
    wanted = products.requested_jobs or set(study.manifest['default_jobs'])
    films = study.output(products.cache)/'media'
    return [*receiver.lzw_jobs(tools('lzw'), films, wanted),
            *receiver.lifecycle_jobs(tools('images'), films, wanted, image=True),
            *formats.demux_jobs(tools('demux'), films, wanted, arms=tuple(programs)),
            *formats.mux_jobs(tools('mux'), films, wanted, work, arms=tuple(programs))]


def guest_cases(study, products, work):
    from reservation_products.guest import Case, PROCESS, Region
    root = study.output(products.cache)
    programs = {arm:study.exe(products, arm).parent for arm in study.manifest['arms']}
    changed = ('vive_gif_copy_canvas','vive_gif_paint_row','vive_gif_prepare_canvas','vive_gif_write_subblocks')
    read = {arm:[p/'demux/bench',root/'media/tc217.gif',1,1,0,2,'--capture'] for arm,p in programs.items()}
    decode = {arm:[p/'images/bench','decode',root/'media/tc217.packets',3,1,'--capture'] for arm,p in programs.items()}
    return [Case('tc217-parsed-process',read,PROCESS,1,'complete packet history',services=changed),
            Case('tc217-parsed-read',read,Region.callback('av_read_frame'),1,'complete packet history',services=changed),
            Case('tc217-parsed-open',read,Region.callback('avformat_open_input'),1,'complete packet history',services=changed),
            Case('tc217-held-send',decode,Region.callback('avcodec_send_packet'),1,'complete image history',services=changed),
            Case('tc217-held-receive',decode,Region.callback('avcodec_receive_frame'),1,'complete image history',services=changed)]
