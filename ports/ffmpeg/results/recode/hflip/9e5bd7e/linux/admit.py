import argparse
import importlib.util
import json
import subprocess
from pathlib import Path

p = argparse.ArgumentParser()
for name in ('stock', 'vive', 'fixtures', 'output'):
    p.add_argument('--' + name, type=Path, required=True)
args = p.parse_args()
helper = Path(__file__).resolve().parents[3] / 'bench.py'
spec = importlib.util.spec_from_file_location('recode_bench', helper)
bench = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bench)
args.output.mkdir(parents=True, exist_ok=False)
records = []

def execute(cmd, output):
    with output.open('wb') as f:
        r = subprocess.run([str(v) for v in cmd], stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.PIPE)
    records.append({'argv': [str(v) for v in cmd], 'output': str(output), 'status': r.returncode, 'stderr': r.stderr.decode(errors='replace')})
    if r.returncode:
        raise RuntimeError(records[-1])

result = {}
for name, case in bench.CASES.items():
    width, height, frames, *_ = case
    source = args.fixtures / (name + '.mkv')
    raw, filtered = (args.output / (name + suffix) for suffix in ('-decoded.yuv', '-stock-flipped.yuv'))
    base = [args.stock, '-v', 'error', '-threads:v', '1', '-i', source, '-map', '0:v:0']
    execute([*base, '-pix_fmt', 'yuv420p', '-threads:v', '1', '-f', 'rawvideo', '-'], raw)
    execute([*base, '-vf', 'hflip', '-pix_fmt', 'yuv420p', '-threads:v', '1', '-f', 'rawvideo', '-'], filtered)
    source_bytes = raw.read_bytes()
    expected = bytearray()
    offset = 0
    for _ in range(frames):
        for w, h in ((width, height), (width // 2, height // 2), (width // 2, height // 2)):
            for _ in range(h):
                expected.extend(source_bytes[offset:offset+w][::-1])
                offset += w
    assert offset == len(source_bytes) and expected == filtered.read_bytes(), name
    outputs = {}
    for arm, exe in (('stock', args.stock), ('vive', args.vive)):
        path = args.output / f'{name}-{arm}.mkv'
        cmd = bench.command(exe, source)
        cmd[cmd.index('-c:v'):cmd.index('-c:v')] = ['-vf', 'hflip']
        execute(cmd, path)
        outputs[arm] = bench.examine(args.stock, path, case)
    assert outputs['stock'] == outputs['vive'], name
    result[name] = {'frames': frames, 'manual_plane_reversal_matches_stock': True,
                    'stream_packets_clocks_extradata_and_decoded_yuv_equal': True}
(args.output / 'admission.json').write_text(json.dumps({'cases': result, 'commands': records}, indent=2) + '\n')
