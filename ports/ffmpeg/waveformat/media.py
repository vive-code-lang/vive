"""Compare shared WAVEFORMAT calls in the actual FFmpeg container registries."""
import argparse
import json
from pathlib import Path
import subprocess


def invoke(command, data=None):
    p = subprocess.run(command, input=data, capture_output=True, timeout=90)
    assert b'Sanitizer' not in p.stderr and b'runtime error:' not in p.stderr, p.stderr[-600:]
    return p


def observations(product, path, pipe=False, fmt=None):
    src = 'pipe:0' if pipe else path
    data = path.read_bytes() if pipe else None
    prefix = ['-v', 'error', *(['-f', fmt] if fmt else [])]
    sample = invoke([product/'ffprobe', *prefix, '-select_streams', 'a:0', '-show_data',
                     '-show_entries', 'stream=codec_name,codec_tag_string,sample_rate,channels,'
                     'channel_layout,time_base,bits_per_sample,bits_per_raw_sample,extradata,extradata_size:'
                     'packet=pts,dts,duration,pos,size,flags', '-of', 'json', src], data)
    packets = invoke([product/'ffmpeg', *prefix, '-i', src, '-map', '0:a:0', '-c:a', 'copy',
                      '-f', 'data', 'pipe:1'], data)
    audio = invoke([product/'ffmpeg', *prefix, '-i', src, '-map', '0:a:0', '-c:a', 'pcm_s16le',
                    '-f', 's16le', 'pipe:1'], data)
    return sample.returncode, json.loads(sample.stdout or '{}'), packets.returncode, packets.stdout, audio.returncode, audio.stdout


def media(samples):
    return {'sony-w64': samples/'w64/w64-pcm16.w64', 'clock-smv': samples/'smv/clock.smv',
            'flcl-wav': samples/'wav/FLCL_Ending_My-short.wav', 'beethoven-wmapro':
            samples/'wmapro/Beethovens_9th-1_small.wma', 'smooth-wmapro': samples/'isom/vc1-wmapro.ism',
            'voice-asf': samples/'wmavoice/streaming_CBR-7K.wma',
            'ms-xma2': samples/'xma2/xma2-multistream-tail.xma', 'fate-xwma': samples/'xwma/ergon.xwma',
            'flac-matroska': samples/'mkv/flac_channel_layouts.mka'}


MOVIES = [
    ('wav-s16', 'sony-w64', 'wav', 'copy', ()),
    ('wav-f32', 'sony-w64', 'wav', 'pcm_f32le', ()),
    ('wav-depth24', 'sony-w64', 'wav', 'pcm_s24le', ()),
    ('wav-96k-f32', 'sony-w64', 'wav', 'pcm_f32le', ('-ar', '96000')),
    ('wav-g726', 'sony-w64', 'wav', 'adpcm_g726', ('-ar', '8000')),
    ('wav-ac3', 'sony-w64', 'wav', 'ac3', ('-ar', '48000')),
    ('wav-eac3', 'sony-w64', 'wav', 'eac3', ('-ar', '48000')),
    ('wav-mp2', 'sony-w64', 'wav', 'mp2', ('-ar', '32000', '-b:a', '96k')),
    ('wav-dfpwm', 'sony-w64', 'wav', 'dfpwm', ()),
    ('w64-alaw', 'sony-w64', 'w64', 'pcm_alaw', ()),
    ('w64-5.1', 'sony-w64', 'w64', 'pcm_s24le', ('-ac', '6', '-ar', '48000')),
    ('avi-s16', 'sony-w64', 'avi', 'pcm_s16le', ()),
    ('avi-ima', 'sony-w64', 'avi', 'adpcm_ima_wav', ()),
    ('mkv-ima', 'sony-w64', 'matroska', 'adpcm_ima_wav', ()),
    ('mkv-wmav2', 'flcl-wav', 'matroska', 'copy', ()),
    ('asf-ima', 'sony-w64', 'asf', 'adpcm_ima_wav', ()),
    ('asf-wmav2', 'flcl-wav', 'asf', 'copy', ()),
    ('mov-ms', 'sony-w64', 'mov', 'adpcm_ms', ()),
    ('mov-wmapro', 'beethoven-wmapro', 'mov', 'copy', ()),
    ('ismv-tag', 'beethoven-wmapro', 'ismv', 'copy', ()),
]


def compare(arms, path, fmt=None):
    rows = {}
    for pipe in (False, True):
        a, b = (observations(p, path, pipe, fmt) for p in arms)
        assert a == b, (path, pipe, a[:1], b[:1], a[2], b[2], len(a[3]), len(b[3]), a[4], b[4], len(a[5]), len(b[5]))
        rc, probe, pr, packets, dr, pcm = a
        rows['pipe' if pipe else 'file'] = dict(
            status=rc, streams=probe.get('streams', []), packets=len(probe.get('packets', [])),
            encoded=[pr, len(packets)], decoded_s16=[dr, len(pcm)])
    return rows


def outputs(arms, src, out):
    results = {}
    for name, input_name, fmt, codec, extras in MOVIES:
        source = src[input_name]
        cases = {}
        for pipe_in, pipe_out in [(False, False), (True, False), (False, True), (True, True)]:
            route = ('pipe' if pipe_in else 'file') + '/' + ('pipe' if pipe_out else 'file')
            wires = []
            for index, arm in enumerate(arms):
                dest = out/f'{name}-{route.replace("/", "-")}-{index}.{fmt}'
                command = ['-v', 'error', '-y', '-i', 'pipe:0' if pipe_in else source,
                           '-map', '0:a:0', '-c:a', codec, '-threads', '1', '-fflags', '+bitexact',
                           '-map_metadata', '-1', *extras]
                if pipe_out and fmt in ('mov', 'ismv'):
                    command += ['-movflags', '+empty_moov+default_base_moof+frag_keyframe']
                command += ['-f', fmt, 'pipe:1' if pipe_out else dest]
                data = source.read_bytes() if pipe_in else None
                r = invoke([arm/'ffmpeg', *command], data)
                wire = r.stdout if pipe_out else (dest.read_bytes() if dest.exists() else b'')
                wires.append((r.returncode, wire))
            assert wires[0] == wires[1], (name, route, [z[0] for z in wires])
            status, wire = wires[0]
            row = dict(status=status, bytes=len(wire))
            if not status and not pipe_in:
                movie = out/(name + ('-streamed.' if pipe_out else '-seekable.') + fmt)
                movie.write_bytes(wire)
                row['media'] = compare(arms, movie)
                if name.startswith('asf-'):
                    row['asf_o'] = compare(arms, movie, 'asf_o')
            cases[route] = row
        results[name] = cases
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--samples", type=Path, required=True, help="upstream FATE sample tree")
    parser.add_argument("--xbox", type=Path, help="additional original Xbox XMA2 WAVE file")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    arms = (args.stock.resolve(), args.candidate.resolve())
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    inputs = media(args.samples.resolve())
    if args.xbox:
        inputs["xbox-wave"] = args.xbox.resolve()
    originals = {name: compare(arms, path) for name, path in inputs.items()}
    writes = outputs(arms, inputs, out)
    (out / "result.json").write_text(json.dumps(dict(originals=originals, outputs=writes), indent=2) + "\n")
    print(len(originals), "original inputs and", sum(map(len, writes.values())), "public cross-container writing routes")


if __name__ == "__main__":
    main()
