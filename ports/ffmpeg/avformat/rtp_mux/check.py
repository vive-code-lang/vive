"""Compare the RTP muxer's session, packetization and real AVIO wire output against FFmpeg."""
from pathlib import Path
from itertools import zip_longest
import argparse
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=Path)
    p.add_argument('candidate', type=Path)
    a = p.parse_args()
    runs = []
    for build in (a.stock.resolve(),a.candidate.resolve()):
        subprocess.run(['make','-f','Makefile','-f',HERE/'client.mk','rtp-mux-client'], cwd=build,check=True)
        r = subprocess.run([build/'rtp-mux-client'],capture_output=True,check=True)
        runs.append((r.stdout.splitlines(),r.stderr.splitlines()))
    for kind,(reference,checked) in zip(('observation','diagnostic'),zip(*runs)):
        for i,(left,right) in enumerate(zip_longest(reference,checked)):
            if left != right:
                raise ValueError(f'{kind} {i}, preceding {reference[max(0,i-2):i]}: {left!r} != {right!r}')
    impossible = subprocess.run([a.candidate.resolve()/"rtp-mux-client","--impossible-payload"],
                                capture_output=True,check=True)
    print(impossible.stdout.splitlines()[-1].decode())
    rows,logs = runs[0]
    print(', '.join(f'{sum(s.startswith(key) for s in rows)} {label}' for key,label in
                    ((b'session ', 'sessions'),(b'write ', 'packet writes'),(b'wire ', 'AVIO datagrams'),(b'codec ', 'codec callbacks'))),
          f'and {len(logs)} diagnostics matched stock')


if __name__ == '__main__':
    main()
