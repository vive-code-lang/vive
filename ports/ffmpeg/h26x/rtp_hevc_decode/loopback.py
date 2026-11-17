"""Feed the registered AVC and HEVC RTP muxer's datagrams into the matching receiver in memory."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from h26x.rtp_hevc_decode.check import HERE, RESET, RTP, Request, decode, run


def access_units(probe, path, codec):
    args = [probe, '-v', 'error', '-f', codec, '-show_packets', '-show_entries', 'packet=pos,size', '-of', 'json', path]
    packets = json.loads(subprocess.check_output(args))['packets']
    with path.open('rb') as f:
        for packet in packets:
            f.seek(int(packet['pos']))
            yield f.read(int(packet['size']))


def send(exe, access, capacity, hevc):
    request = struct.pack('>HBBHH', capacity, int(hevc), 0, len(access), 65534)
    request += b''.join(struct.pack('>I', len(data)) + data for data in access)
    out = subprocess.run([exe], input=request, capture_output=True, check=True).stdout
    state = struct.unpack_from('>8I', out)
    if 32 + state[-2] + state[-1] != len(out):
        raise ValueError('RTP muxer returned an incomplete capture')
    packets = []
    at = 32
    while at < 32 + state[-2]:
        length, = struct.unpack_from('>I', out, at)
        packets.append(out[at+4:at+4+length])
        at += length + 4
    return packets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path)
    parser.add_argument('candidate', type=Path)
    parser.add_argument('--h264', type=Path, nargs='+', default=[])
    parser.add_argument('--hevc', type=Path, nargs='+', default=[])
    parser.add_argument('--stock-sender', type=Path)
    parser.add_argument('--candidate-sender', type=Path)
    a = parser.parse_args()
    pairs = [((a.stock_sender or a.stock).resolve(), a.stock.resolve()),
             ((a.candidate_sender or a.candidate).resolve(), a.candidate.resolve())]
    for sender,receiver in pairs:
        for build,port,client in ((sender, HERE.parent/'rtp_h26x_encode', 'rtp-h26x-client'),
                                  (receiver, HERE, 'rtp-hevc-client')):
            subprocess.run(['make','-f','Makefile','-f',port/'client.mk',client],cwd=build,check=True)
    total = frames = streams = 0
    clips = [('h264',f) for f in a.h264] + [('hevc',f) for f in a.hevc]
    if not clips:
        parser.error('specify --h264 or --hevc elementary streams')
    for codec, clip in clips:
        access = list(access_units(pairs[0][1]/'ffprobe', clip, codec))
        baseline = decode(pairs[0][1], clip.read_bytes(), codec)
        for capacity in (128,1200):
            compared = []
            for sender,receiver in pairs:
                wire = send(sender/'rtp-h26x-client', access, capacity, codec == 'hevc')
                if not wire:
                    raise ValueError(f'{clip}: sender emitted no packets')
                payload_type = wire[0][1] & 127
                start = Request(RESET,b'H265' if codec == 'hevc' else b'H264',seq=payload_type)
                events,_ = run(receiver,[start, *(Request(RTP,p) for p in wire)])
                media = b''.join(row[2] for row in events[1:])
                if decode(receiver,media,codec) != baseline:
                    raise ValueError(f'{clip}, RTP capacity {capacity}: decoded frames changed')
                compared.append((wire,events))
            if compared[0] != compared[1]:
                raise ValueError(f'{clip}, RTP capacity {capacity}: stock and candidate datagrams or received packets differ')
            total += len(compared[0][0])
            frames += sum(bool(re.match(rb'\s*\d+,',line)) for line in baseline.splitlines())
            streams += 1
    print(f'{streams} complete RTP mux/demux round trips, {total} exact datagrams and {frames} decoded frames')


if __name__ == '__main__':
    main()
