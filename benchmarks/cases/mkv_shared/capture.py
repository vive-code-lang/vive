#!/usr/bin/env python3
"""Capture bounded access units from the original bitexact FFmpeg 8.1.1 Matroska mux."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT/'ports/ffmpeg'))
from matroska.check import lace_wire
from remux.check import dump_bytes


def capture(stock, output):
    with tempfile.TemporaryDirectory(prefix='mkv-capture-') as temp:
        work = Path(temp)
        cmd = [stock/'ffmpeg','-v','error','-y']
        for track in range(2):
            samples = work/f'{track}.s16'
            samples.write_bytes(b''.join(struct.pack('<h', ((i*(11+track*18))%65536)-32768) for i in range(32000)))
            cmd += ['-f','s16le','-ar','8000','-ac','1','-i',samples]
        movie = work/'mux-file.mkv'
        subprocess.run([*cmd,'-map','0:a','-map','1:a','-c:a:0','pcm_s16le','-c:a:1','flac',
                        '-flags','+bitexact','-fflags','+bitexact','-write_crc32','0','-cluster_time_limit','180',
                        '-f','matroska',movie],check=True)
        result = json.loads(subprocess.check_output([stock/'ffprobe','-v','error','-fflags','+nofillin+noparse',
                             '-show_packets','-show_data','-of','json',movie]))
    tracks = [[(track,int(row['pts']),dump_bytes(row['data'])) for row in result['packets'] if row['stream_index']==track]
              for track in (0,1)]
    assert [len(track) for track in tracks] == [63,56]
    assert sum(len(payload) for track in tracks for _,_,payload in track) == 82918
    output.mkdir(parents=True,exist_ok=True)
    # The middle group has both signs of EBML size difference. The final
    # group has a positive difference that needs two encoded bytes.
    flac_groups = [tracks[1][i:i+4] for i in (0,24,52)]
    packets = tracks[0][:4]+[p for group in flac_groups for p in group]
    with (output/'packets.bin').open('wb') as tape:
        tape.write(struct.pack('<I',len(packets)))
        for track,pts,payload in packets:
            tape.write(struct.pack('<III',track,pts,len(payload))+payload)
    pcm = [p for _,_,p in tracks[0][:4]]
    flac = [[p for _,_,p in group] for group in flac_groups]
    maximum = [pcm[0][i:i+4] for i in range(0,len(pcm[0]),4)]
    rows = [(mode,group) for mode in (1,3) for group in [pcm,*flac]]
    rows += [(2,pcm),(2,maximum)]
    with (output/'laces.bin').open('wb') as tape:
        tape.write(struct.pack('<I',len(rows)))
        for mode,group in rows:
            wire = lace_wire(group,mode)
            tape.write(struct.pack('<III',mode,len(group),len(wire)))
            tape.write(b''.join(struct.pack('<I',len(frame)) for frame in group))
            tape.write(wire)
    print(f'{len(packets)} captured packets, {len(rows)} blocks')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg-dir', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path, default=HERE)
    args = parser.parse_args()
    capture(args.ffmpeg_dir, args.output_dir)
