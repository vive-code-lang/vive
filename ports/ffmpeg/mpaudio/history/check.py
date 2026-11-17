"""Compare every live Layer III history/cursor transition and concealed overlap against stock."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.adu.check import packets
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command, make_command


def observed(build, out):
    src = (build/'src/libavcodec').resolve()
    out.mkdir(parents=True, exist_ok=True)
    text = (src/'mpegaudiodec_template.c').read_text()
    struct_end = '} MPADecodeContext;'
    assert text.count(struct_end) == 1
    text = text.replace(struct_end, struct_end+'\n#include "'+str(HERE/'observe.h')+'"')
    wrapper = '''
static void switch_buffer(MPADecodeContext *s, int *pos, int *end, int *whole)
{
    int pending = s->in_gb.buffer != NULL;
    history_actual_switch(s, pos, end, whole);
    history_observe(s, pending && !s->in_gb.buffer ? 'S' : 'X', *pos, *end, *whole);
}
'''
    checked = '#define CONFIG_LIBVIVE_MPAUDIO 1' in (build/'config.h').read_text()
    history = '#include "vive_mpa_history_adapter.h"'
    if checked and history in text:
        text = text.replace(history, '#define switch_buffer history_actual_switch\n'+history+
                            '\n#undef switch_buffer\n'+wrapper)
    else:
        match = re.search(r'static void switch_buffer\([^;]+?\)\n\{', text)
        assert match
        end = text.index('\n}\n',match.end())+3
        text = (text[:match.start()] + text[match.start():end].replace('void switch_buffer(', 'void history_actual_switch(', 1)
                + wrapper + text[end:])
    begin = '    for (; gr < nb_granules; gr++)'
    finish = '    if(nb_frames < 0)'
    decode = '        nb_frames = mp_decode_layer3(s);'
    decoder = '#include "vive_mpa_decoder_adapter.h"'
    if checked and decoder in text:
        cmd, _ = compile_command(build,'libavcodec/mpegaudiodec_fixed.c')
        includes = [Path(token[2:]) for token in cmd if token.startswith('-I') and len(token) > 2]
        header = next(p/'vive_mpa_decoder_adapter.h' for p in includes if (p/'vive_mpa_decoder_adapter.h').exists())
        bindings = header.read_text()
        call = 'return history_begin(decoder_ctx(host), back, granules, 1, first);'
        assert bindings.count(call) == 1
        bindings = bindings.replace(call, '''int status = history_begin(decoder_ctx(host), back, granules, 1, first);
    if (status >= 0) history_observe(decoder_ctx(host), 'B', *first, back, granules);
    return status;''')
        call = 'return history_finish(job->s, job->packet + HEADER_SIZE, job->size - HEADER_SIZE, slots);'
        assert bindings.count(call) == 1
        bindings = bindings.replace(call, '''int observed_slots = slots;
    history_inject(job->s, job->packet + HEADER_SIZE, job->size - HEADER_SIZE, &observed_slots);
    int status = history_finish(job->s, job->packet + HEADER_SIZE, job->size - HEADER_SIZE, observed_slots);
    history_observe(job->s, 'F', observed_slots, job->size, 0);
    return status < 0 ? status : (observed_slots != slots ? observed_slots : 0);''')
        traced_binding = out/'decoder.h'
        traced_binding.write_text(bindings)
        text = text.replace(decoder, '#include "'+str(traced_binding)+'"')
    else:
        assert text.count(begin) == text.count(finish) == text.count(decode) == 1
        text = text.replace(decode, decode+'\n        history_inject(s, buf + HEADER_SIZE, buf_size - HEADER_SIZE, &nb_frames);')
        text = text.replace(begin, "    history_observe(s, 'B', gr, main_data_begin, nb_granules);\n"+begin)
        text = text.replace(finish, "    if (s->layer == 3) history_observe(s, 'F', nb_frames, buf_size, 0);\n"+finish)
    template = out/'observed.c'
    template.write_text(text)
    objects = []
    for variant in ('fixed', 'float'):
        name = 'mpegaudiodec_'+variant
        entry, obj = out/(name+'.c'), out/(name+'.o')
        entry.write_text((src/entry.name).read_text().replace('"mpegaudiodec_template.c"', f'"{template}"'))
        cmd, orig = compile_command(build, 'libavcodec/'+name+'.c')
        cmd[cmd.index(orig)] = entry
        cmd[cmd.index('-o')+1] = obj
        if '-MF' in cmd:
            cmd[cmd.index('-MF')+1] = out/(name+'.d')
        subprocess.run([cmd[0], '-I'+str(src), *cmd[1:]], cwd=build, check=True)
        objects.append(obj)
    link = make_command(build, 'ffmpeg_g', '-W', 'libavcodec/libavcodec.a')
    exe = out/'ffmpeg'
    link[link.index('-o')+1] = exe
    where = next(i for i, arg in enumerate(link) if arg in ('-lavcodec', 'libavcodec/libavcodec.a'))
    link[where:where] = objects
    subprocess.run(link, cwd=build, check=True)
    return exe


def cases(samples, out):
    sources = sorted(samples.rglob('*.mp3')) + sorted(samples.rglob('*.bit'))
    for path in sources:
        yield path, ()
    # A seek begins after physical slots referenced by the first granule.
    # The CRC case forces failure before any bit reservoir is selected.
    stream = packets(samples/'mpeg1-joint-crc.mp3')
    raw = [x[0] for x in stream]
    start = max(range(1, len(raw) - 3), key=lambda i: int.from_bytes(raw[i][6:8], 'big') >> 7)
    seek = out/'seek.mp3'
    seek.write_bytes(b''.join(raw[start:start+8]))
    yield seek, ()
    corrupt = bytearray(raw[start])
    corrupt[4] ^= 255
    crc = out/'crc.mp3'
    crc.write_bytes(b''.join([*raw[start-1:start], corrupt, *raw[start+1:start+5]]))
    yield crc, ('-err_detect', 'crccheck+explode')


def summarize(trace, counts):
    meta = struct.Struct('=15i')
    at = 0
    while at < len(trace):
        row = meta.unpack_from(trace, at)
        event = chr(row[0])
        counts[event] += 1
        if event == 'B':
            counts['concealed_granules'] += row[11]
        if event == 'F' and row[11] < 0:
            counts['failed_frames'] += 1
        at += meta.size + row[-1]
    assert at == len(trace)


def grade(stock, checked, samples, work):
    work.mkdir(parents=True, exist_ok=True)
    bins = [observed(b.resolve(), work/n) for b,n in ((stock,'stock'),(checked,'checked'))]
    trace = work/'transitions.bin'
    counts = Counter()
    def compare(path, codec, fmt, flags, repair=None):
        args = ['-v','error','-threads','1',*flags,'-c:a',codec,'-f','mp3','-i',path,'-f',fmt,'-']
        env = os.environ | {'VIVE_MPA_HISTORY_TRACE':str(trace)}
        if repair is not None:
            env['VIVE_MPA_HISTORY_REPAIR'] = str(repair)
        outcomes = []
        for exe in bins:
            trace.write_bytes(b'')
            proc = subprocess.run([exe,*args], capture_output=True, env=env)
            warnings = re.findall(rb'invalid (?:old|new) backstep -?\d+', proc.stderr)
            outcomes.append((proc.returncode, proc.stdout, trace.read_bytes(), warnings))
        ref, actual = outcomes
        if ref != actual:
            first = next((i for i,(a,b) in enumerate(zip(ref[2],actual[2])) if a != b), None)
            raise AssertionError((path, codec, flags, ref[0], actual[0], ref[1] == actual[1],
                                  len(ref[2]), len(actual[2]), first, ref[3], actual[3]))
        assert ref[2], (path, codec)
        return ref
    for path, options in cases(samples, work):
        for codec, fmt in [('mp3', 's16le'), ('mp3float', 'f32le')]:
            for flags in ((), ('-cpuflags','0')):
                _, pcm, transitions, _ = compare(path, codec, fmt, (*flags, *options))
                counts['decodes'] += 1
                counts['pcm_bytes'] += len(pcm)
                summarize(transitions, counts)
    assert counts['S'] and counts['B'] and counts['F'] and counts['concealed_granules'] and counts['failed_frames'], counts
    for codec,fmt in [('mp3','s16le'), ('mp3float','f32le')]:
        for kind, warning in enumerate([b'invalid old backstep -1', b'invalid old backstep 513',
                                        None, b'invalid new backstep -1', None, None]):
            _, _, recorded, warnings = compare(samples/'mpeg1-stereo-vbr.mp3', codec, fmt, (), kind)
            repair = Counter()
            summarize(recorded, repair)
            assert repair['I'] and (warning is None or warning in warnings), (codec, kind, warnings)
            counts['injected_repair_decodes'] += 1
    return dict(counts)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ('stock', 'checked', 'samples', 'work'):
        p.add_argument('--'+arg, type=Path, required=True)
    a = p.parse_args()
    print(grade(a.stock, a.checked, a.samples.resolve(), a.work.resolve()))
