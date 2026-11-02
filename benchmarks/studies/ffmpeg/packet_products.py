"""Run the original registered bitstream-filter clients and indexed Matroska writers."""
from functools import partial
from pathlib import Path
import sys
from unittest.mock import patch

from archived import module, sample
from model import HERE, Job

# Filename, demuxed packet count, input payload bytes, filtered bytes per pass.
# The original API witnesses supply all four values independently of these builds.
FILTERS = {
    'h264-annexb': ('h264', 'h264_mp4toannexb', 'h264/ps_prefix_first_idr.mp4', 10, 46916, 46954),
    'hevc-annexb': ('hevc', 'hevc_mp4toannexb', 'hevc/extradata-reload-multi-stsd.mov', 4, 4089, 4257),
    'vvc-annexb': ('vvc', 'vvc_mp4toannexb', 'mpeg/vvc_basic_track.mp4', 60, 70370, 70806),
    'mjpega': ('mjpeg', 'mjpegadump', 'jpg/george-insect-rgb-baseline.jpg', 1, 2627, 2671),
    'jfif': ('mjpeg', 'mjpeg2jpeg', 'jpg/george-insect-rgb-baseline.jpg', 1, 2627, 3065),
}


def api_observation(count, payload, emitted, path):
    ns, loops, packets, input_bytes, outputs, output_bytes, witness = map(int, path.read_text().split())
    if ns <= 0 or (packets, input_bytes, outputs, output_bytes) != (count, payload, loops*count, loops*emitted):
        raise ValueError(f'{path.name}: unexpected registered AVBSF witness {path.read_text().strip()}')
    return loops, packets, input_bytes, outputs, output_bytes, witness


def api_clock(path):
    ns, loops, packets, input_bytes, outputs, output_bytes, _ = map(int, path.read_text().split())
    return dict(operation_cpu_ns=ns, passes=loops, input_packets=loops*packets,
                input_payload_bytes=loops*input_bytes, output_packets=outputs, output_payload_bytes=output_bytes)


def receive_clients(products, work, key, codec, name, exes):
    bench = module(products, key, 'bsf/h264_annexb/bench.py')
    clients = {}
    for arm, exe in exes.items():
        client = work/('receive-' + arm)
        if key == 'h264-annexb':
            bench.cc(exe.parent, client)
        else:
            bench.cc(exe.parent, client, codec, name)
        clients[arm] = client
    return clients


def packet_jobs(label, clients, exes, codec, name, source, count, payload, emitted):
    from recipes import sized

    minimum = 65536
    commands = {arm:[exe, source, minimum] for arm, exe in clients.items()}
    jobs = [Job(label+'receive', commands, partial(api_observation, count, payload, emitted),
                count*((minimum+payload-1)//payload), 'public output packet', api_clock)]
    wire_format = 'data' if name == 'imxdump' else codec
    args = ['-nostdin', '-v','error','-i',source,'-map','0:v:0','-c:v','copy','-bsf:v',name,'-f',wire_format,'pipe:1']
    jobs.append(Job(label+'elementary', {arm:[exe,*args] for arm,exe in exes.items()}, partial(sized, emitted),
                    count, 'output packet'))
    return jobs


def filtered(products, work, key):
    codec, name, relative, count, payload, emitted = FILTERS[key]
    # Both historical MJPEG build drivers use the same stock configuration.
    stock_key = 'mjpega' if key == 'jfif' else key
    exes = {'stock':products.exe('stock',f'historical/{stock_key}/stock/ffmpeg'),
            'checked':products.exe('checked',f'historical/{key}/vive/ffmpeg')}
    if key == 'jfif':
        exes['previous'] = products.exe('previous','historical/jfif-previous/vive/ffmpeg')
    clients = receive_clients(products, work, key, codec, name, exes)
    film = sample(products, key, relative)
    jpeg = key in ('mjpega', 'jfif')
    jobs = packet_jobs('jpeg-' if jpeg else '', clients, exes, codec, name, film, count, payload, emitted)
    scope = (f'{film.name} contains {count} original packet(s), {payload:,} input bytes and {emitted:,} filtered bytes '
             'per pass. The original AVBSF client measures send, receive and release with its process CPU clock. '
             'A fresh FFmpeg command writes the complete elementary stream for byte comparison.')
    if jpeg:
        avi = sample(products, 'mjpeg-avi', 'mjpeg/mjpeg_field_order.avi')
        avi_size = 715123 if key == 'mjpega' else 716251
        jobs.extend(packet_jobs('avi-', clients, exes, codec, name, avi, 3, 714991, avi_size))
        tag = 'mjpa' if key == 'mjpega' else 'jpeg'
        for label, source, packets, size in [('jpeg', film, count, emitted), ('avi', avi, 3, avi_size)]:
            job = label + '-quicktime'
            commands = {arm:[exe,'-y','-nostdin','-v','error','-fflags','+bitexact','-i',source,'-map','0:v:0',
                             '-c:v','copy','-bsf:v',name,'-tag:v',tag,'-map_metadata','-1','-fflags','+bitexact',
                             '-f','mov',work/f'{job}-{arm}.mov'] for arm, exe in exes.items()}
            def mov_observation(path, size=size):
                movie = path.with_suffix('.mov')
                if movie.stat().st_size <= size:
                    raise ValueError(f'{movie} lacks the QuickTime packets')
                return movie.read_bytes()
            jobs.append(Job(job,commands,mov_observation,packets,'output packet'))
        scope += (' The three original field-order AVI packets carry AVI1 APP0 headers. The named QuickTime outputs '
                  'preserve the video tags and are compared byte for byte.')
        if key == 'jfif':
            scope += (' The previous checked implementation writes Huffman tables per packet. Each command starts '
                      'in a fresh process, and the receive loop reuses one AVBSF context.')
    return jobs, scope


def imx(products, work):
    from recipes import raw

    exes = {arm:products.exe(arm,f'historical/imx/{side}/ffmpeg') for arm,side in [('stock','stock'),('checked','vive')]}
    source = products.inputs.get('imx', HERE/'packet_products/imx-six.mov')
    bench = module(products, 'imx', 'bsf/check.py')
    probes = {arm:[bench.client(exe.parent, work, fixture='imx_probe.c')] for arm,exe in exes.items()}
    clients = receive_clients(products, work, 'imx', 'mpeg2video', 'imxdump', exes)
    jobs = packet_jobs('', clients, exes, 'mpeg2video', 'imxdump', source, 6, 11992, 12112)
    jobs.append(Job('custody',probes,raw,17,'historical boundary size'))
    return jobs, ('Replay all six genuine MPEG-2 AVPackets from the original 32×32 public test movie and compare '
                  'the full KLV stream. The separate original IMX client exercises 17 sizes through 16 MiB+1, '
                  'allocation and property failure, payload padding, opaque and side-data references, EOF, flush and reuse. '
                  'The operation CPU clock comes from the registered AVBSF client.')


def indexed(products, work):
    from recipes import media

    exes = {'stock':products.exe('stock','historical/indexed-mkv/stock/ffmpeg'),
            'control':products.exe('control','historical/indexed-mkv/control/vive-ffmpeg'),
            'checked':products.exe('checked','historical/indexed-mkv/vive/vive-ffmpeg')}
    stock = exes['stock']
    # The original authoring/ namespace must resolve within the archived port.
    with patch.object(sys, 'path', [p for p in sys.path if Path(p or '.').resolve() != HERE]):
        duration = module(products, 'indexed-mkv', 'recode/av/duration.py')
        av = module(products, 'indexed-mkv', 'results/recode/av/bench.py')
        cues = module(products, 'indexed-mkv', 'mkv_mux/check_index.py')
    source = products.inputs.get('indexed-mkv')
    if source is None:
        fixtures = work/'fixtures'
        fixtures.mkdir()
        (fixtures/'short.mkv').write_bytes((HERE/'fixtures/recode-short.mkv').read_bytes())
        source, _, _ = av.make_input(stock, fixtures, work, 'short', None)
    jobs = []
    for sink in ('pipe','file'):
        name = 'indexed-' + sink
        commands = {arm:av.command(exe,source,'-' if sink=='pipe' else work/f'{name}-{arm}.mkv')
                    for arm,exe in exes.items()}

        def observe(path, sink=sink):
            movie = path if sink == 'pipe' else path.with_suffix('.mkv')
            facts, payloads = av.inspect(stock, movie)
            timing = duration.info(movie)
            if len(facts['default']) != 14 or timing['duration_ticks'] != 375:
                raise ValueError(f'{movie.name} differs from the original 14-packet, 375-ms short recode')
            if sink == 'file' and path.stem.endswith('-checked'):
                index = cues.inspect(stock.with_name('ffprobe'), movie)
                if index['successful_keyframe_seeks'] == 0:
                    raise ValueError(f'{movie.name} has no resolved Cues')
            return facts, payloads, timing, media(stock, movie, 9)[1]
        jobs.append(Job(name,commands,observe,14,'output packet'))
    return jobs, ('Nine MPEG-4 pictures and 18,000 PCM samples from the historical short corpus. Stock, the '
                  'indexed Vive writer and its matched C-writer relink run the same recode through pipe and '
                  'seekable output. The preflight compares 14 packet payloads and timestamps, both decoded streams '
                  'and physical Segment Duration, then resolves the checked file’s Cues and seeks with stock ffprobe.')


RECIPES = {key:partial(filtered,key=key) for key in FILTERS}
RECIPES.update({'imx':imx, 'indexed-mkv':indexed})
