"""Compare native PNG/APNG frame pixels and public metadata across the registered decoder paths."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from png_file_check import assemble, chunks, vectors
from apng.check import frames, records

STILLS = ('gray8', 'gray16', 'rgb24', 'rgb48', 'rgba', 'rgba64', 'ya8', 'ya16', 'int_rgb24')
ANIMATIONS = ('clock', 'o_sample', 'apng_out_of_order_frames', '015', 'alogo')

def corpus(samples):
    for name in STILLS:
        yield 'fate-png', name, (samples/'png1'/('lena-'+name+'.png')).read_bytes()
    for name in ANIMATIONS:
        yield 'fate-apng', name, (samples/'apng'/(name+'.png')).read_bytes()
    yield 'fate-png', 'stream-metadata', (samples/'filter/pixelart0.png').read_bytes()
    for case in vectors():
        yield 'png', case.name, case.data
    for color, depth in [(0,8), (0,16), (2,8), (2,16), (4,8), (4,16), (6,8), (6,16)]:
        for interlace in (0,1):
            for poster in (0,1):
                fs = frames()
                packet = assemble(records(13, 9, fs, color=color, depth=depth, adam=interlace, poster=poster))
                yield 'apng', f'{color}-{depth}-{interlace}-{poster}', packet
    for color, depth in [(0,2), (0,4), (3,1), (3,2), (3,4), (3,8)]:
        fs = [frames()[0], frames()[0]]
        pr = [(b'PLTE', bytes(range(24))),(b'tRNS', bytes(range(8)))] if color == 3 else []
        yield 'packed-apng', f'{color}-{depth}', assemble(records(13,9,fs,color=color,depth=depth,metadata=pr))

def observe(build, path):
    ffmpeg = [build/'ffmpeg', '-v','error','-threads','1','-i',path,
              '-map','0:v:0','-threads','1','-fps_mode','passthrough','-c:v','rawvideo','-f','rawvideo','pipe:1']
    ffprobe = [build/'ffprobe','-v','error','-threads','1','-show_frames','-of','json',path]
    image = subprocess.run(ffmpeg, capture_output=True)
    desc = subprocess.run(ffprobe, capture_output=True)
    return image.returncode, image.stdout, desc.returncode, json.loads(desc.stdout).get('frames', [])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('stock-build','checked-build','samples','out'):
        parser.add_argument('--'+flag, type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    result = dict(cases=0, frames=0, native_bytes=0, groups={})
    for group, name, data in corpus(args.samples):
        path = args.out/f'{group}-{name}.png'
        path.write_bytes(data)
        baseline = observe(args.stock_build, path)
        checked = observe(args.checked_build, path)
        if baseline != checked:
            raise AssertionError(f'{group}/{name}: stock {baseline[0]}/{len(baseline[1])}/{len(baseline[3])}, checked {checked[0]}/{len(checked[1])}/{len(checked[3])}')
        if group.startswith('fate-') and (baseline[0] or not baseline[3]):
            raise AssertionError(f'{name}: upstream sample did not produce a frame')
        result['cases'] += 1
        result['frames'] += len(baseline[3])
        result['native_bytes'] += len(baseline[1])
        result['groups'][group] = result['groups'].get(group, 0) + 1
    (args.out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__ == '__main__':
    main()
