"""Exercise the MPEG reader, parser, decoder, encoder and muxers in one FFmpeg process."""
import argparse
from pathlib import Path
import re
import subprocess


def grade(stock, checked, samples, work):
    work.mkdir(exist_ok=True, parents=True)
    totals = dict(encodes=0, decodes=0, remuxes=0, packet_bytes=0, pcm_bytes=0)

    def compare(args, data=None, seekable=False):
        rows = []
        for name, exe in [('stock', stock), ('checked', checked)]:
            output = work / (name + '.media') if seekable else 'pipe:1'
            proc = subprocess.run([exe, '-y', '-nostdin', '-v', 'error', *args, output],
                                  input=data, capture_output=True)
            errors = re.sub(rb'0x[0-9a-f]+', b'PTR', proc.stderr)
            rows.append((proc.returncode, errors, output.read_bytes() if seekable and not proc.returncode else proc.stdout))
        assert rows[0] == rows[1], (args, rows[0][:2], rows[1][:2], [len(r[2]) for r in rows])
        if rows[0][0]: raise RuntimeError((args, rows[0][1]))
        return rows[0][2]

    clips = [('mpeg1-stereo-vbr.mp3', 48000), ('mpeg2-mono-crc.mp3', 24000), ('mpeg25-joint-crc.mp3', 32000)]
    for filename, rate in clips:
        clip = samples / filename
        for float_input in (False, True):
            decoder = 'mp3float' if float_input else 'mp3'
            for encoder in ('mp2', 'mp2fixed'):
                source, data = ('pipe:0', clip.read_bytes()) if float_input else (clip, None)
                encoded = compare(['-c:a', decoder, '-f', 'mp3', '-i', source, '-map', '0:a:0',
                                   '-frames:a', '9', '-ar', str(rate), '-c:a', encoder, '-b:a', '128k',
                                   '-map_metadata', '-1', '-f', 'mp2'], data)
                assert len(encoded) > 8 * 192
                totals['encodes'] += 1; totals['packet_bytes'] += len(encoded)
                for target, fmt in [('mp2', 's16le'), ('mp2float', 'f32le')]:
                    audio = compare(['-c:a', target, '-f', 'mp3', '-i', 'pipe:0', '-f', fmt], encoded)
                    assert audio
                    totals['decodes'] += 1; totals['pcm_bytes'] += len(audio)
        for seekable, version in [(True, 3), (False, 4)]:
            remux = compare(['-f', 'mp3', '-i', clip, '-map', '0:a:0', '-c', 'copy', '-map_metadata', '-1',
                             '-metadata', 'title=Vive stream', '-metadata', 'artist=MPEG audio',
                             '-write_id3v1', '1', '-write_xing', '1', '-id3v2_version', str(version),
                             '-fflags', '+bitexact', '-f', 'mp3'], seekable=seekable)
            assert remux.startswith(b'ID3') and remux[-128:-125] == b'TAG'
            totals['remuxes'] += 1; totals['packet_bytes'] += len(remux)
    print(totals)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('stock', 'checked', 'samples', 'work'): p.add_argument('--'+key, type=Path, required=True)
    a = p.parse_args(); grade(a.stock.resolve(), a.checked.resolve(), a.samples, a.work)
