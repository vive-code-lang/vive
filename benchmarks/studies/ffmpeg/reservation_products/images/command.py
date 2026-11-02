"""Run the original complete image commands, preserving their file and stdin scopes."""
from pathlib import Path
from time import monotonic_ns
import argparse
import json
import os
import subprocess
import sys


def invocation(codec, exe, mode, path, packet, output, operation):
    via_pipe = mode == 'pipe'
    src = 'pipe:0' if via_pipe else str(path)
    common = [str(exe), '-nostdin', '-v', 'error']
    if codec == 'xwd':
        return [*common, '-threads', '1', '-f', 'xwd_pipe', '-i', src, '-map', '0:v:0',
                '-threads', '1', '-c:v', 'rawvideo' if operation == 'decode' else 'xwd',
                '-f', 'rawvideo' if operation == 'decode' else 'image2pipe', '-y', output]
    if codec == 'sgi':
        framing = ['-f', 'sgi_pipe', '-frame_size', str(len(packet))] if via_pipe else []
        return [*common, '-y', '-threads', '1', *framing, '-i', src, '-frames:v', '1',
                '-c:v', 'sgi', '-threads:v', '1', '-f', 'image2pipe' if via_pipe else 'image2', output]
    framing = ['-f','image2pipe','-frame_size',str(len(packet))] if via_pipe else ['-f','image2']
    return [*common, *framing, '-c:v', codec, '-i', src, '-frames:v','1','-threads','1',
            '-c:v',codec,'-rle','1','-f','image2pipe',output]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('qualify', 'time'))
    parser.add_argument('codec')
    parser.add_argument('exe', type=Path)
    parser.add_argument('channel', choices=('file', 'pipe'))
    parser.add_argument('operation', choices=('decode', 'transcode'))
    parser.add_argument('output', type=Path)
    parser.add_argument('paths', nargs='+', type=Path)
    args = parser.parse_args()
    payloads = [p.read_bytes() for p in args.paths]
    targets = []
    for _ in args.paths:
        if args.codec == 'sgi' and args.channel == 'file':
            targets.append(str(args.output))
        elif args.codec == 'xwd' and args.mode == 'time':
            targets.append(os.devnull)
        else:
            targets.append('pipe:1')
    output = []
    byte_count = 0
    start = monotonic_ns()
    for path, packet, target in zip(args.paths, payloads, targets):
        argv = invocation(args.codec, args.exe, args.channel, path, packet, target, args.operation)
        value = subprocess.check_output(argv, input=packet if args.channel == 'pipe' else None)
        if target == str(args.output):
            byte_count += args.output.stat().st_size
            if args.mode == 'qualify':
                value = args.output.read_bytes()
        else:
            byte_count += len(value)
        if args.mode == 'qualify':
            output.append(value)
    elapsed = monotonic_ns() - start
    if args.mode == 'time':
        print(json.dumps({'operation_ns': elapsed, 'output_bytes': byte_count,
                          'commands': len(args.paths), 'frames': 16 if args.codec == 'xwd' else len(args.paths)}))
    else:
        for value in output:
            sys.stdout.buffer.write(len(value).to_bytes(8,'big'))
            sys.stdout.buffer.write(value)


if __name__ == '__main__':
    main()
