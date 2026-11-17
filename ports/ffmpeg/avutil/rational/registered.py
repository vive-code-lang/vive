"""Exercise rational selection inside FFmpeg's IRCAM muxer, untile and MPEG encoder."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from avutil.rational.check import run


def registered(stock, checked, binary32=None, nearest=None, gcd=None):
    pcm = b''.join(((i*12879) % 65536).to_bytes(2, 'little') for i in range(1024))
    raw = bytes((i*29+i//256) % 256 for i in range(16*16*3//2*7))
    video = ['-f','rawvideo','-pixel_format','yuv420p','-video_size','16x16',
             '-framerate','29:1','-i','pipe:0','-threads','1']
    jobs = [
        ('IRCAM sample rate', ['-f','s16le','-ar','44101','-ac','1','-i','pipe:0',
             '-c:a','pcm_s16le','-f','ircam','pipe:1'], pcm, binary32),
        ('untile filter time base', [*video,'-vf','untile=2x2','-fps_mode','passthrough',
             '-enc_time_base','filter','-c:v','rawvideo','-f','framecrc','pipe:1'], raw, gcd),
        ('MPEG frame-rate selection', [*video,'-c:v','mpeg1video','-q:v','3',
             '-f','mpeg1video','pipe:1'], raw, nearest),
    ]
    rows = []
    for name, args, source, mutant in jobs:
        def output(directory):
            return run([directory/'ffmpeg','-v','error',*args],source)
        ref = output(stock)
        assert output(checked) == ref, name
        record = dict(command=name, argv=args, output_bytes=len(ref))
        if name == 'IRCAM sample rate':
            assert struct.unpack_from('<f',ref,4)[0] == 44101 and ref[1024:] == pcm
        elif name == 'untile filter time base':
            row, = (s for s in ref.splitlines() if s.startswith(b'#tb'))
            record['stock_time_base'] = row.decode()
            assert row == b'#tb 0: 1/116' and len([s for s in ref.splitlines() if s.startswith(b'0,')]) == 28
        else:
            assert ref.startswith(b'\0\0\1\xb3')
            record['stock_sequence_frame_rate_code'] = ref[7] & 15
        if mutant:
            different = output(mutant)
            assert different != ref, (name, 'mutation was not observed')
            if name=='IRCAM sample rate':
                assert different[:4] == ref[:4] and different[5:] == ref[5:]
                record['changed_sample_rate_bits'] = struct.unpack_from('<I',different,4)[0]
                record['stock_sample_rate_bits'] = struct.unpack_from('<I',ref,4)[0]
            elif name=='untile filter time base':
                row, = (s for s in different.splitlines() if s.startswith(b'#tb'))
                assert row != record['stock_time_base'].encode()
                record['changed_time_base'] = row.decode()
            else:
                assert different.startswith(b'\0\0\1\xb3')
                record['changed_sequence_frame_rate_code'] = different[7] & 15
                assert record['changed_sequence_frame_rate_code'] != record['stock_sequence_frame_rate_code']
        rows.append(record)
    return rows


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ('stock','checked','binary32','nearest','gcd','report'):
        cli.add_argument('--'+name, type=Path, required=name in ('stock','checked','report'))
    a=cli.parse_args()
    rows=registered(a.stock.resolve(),a.checked.resolve(),a.binary32,a.nearest,a.gcd)
    a.report.write_text(json.dumps(rows,indent=2)+'\n')
    print(len(rows),'physical media commands matched stock')
