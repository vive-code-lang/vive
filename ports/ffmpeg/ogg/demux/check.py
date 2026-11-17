"""Compare public packet bytes, timestamps, metadata, seeks and retained references."""
import argparse
from itertools import chain
from pathlib import Path
import json
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from lacing_check import inputs as lacing_inputs
from registered_check import cases as opus_inputs


def output(argv, wire=None):
    result = subprocess.run(argv, input=wire, capture_output=True)
    return result.returncode, result.stdout


def compare_pair(binaries, args, wire=None):
    stock, checked = [output([binary, *args], wire) for binary in binaries]
    if stock != checked:
        raise ValueError(f'{args}: stock exit {stock[0]}, checked exit {checked[0]}, '
                         f'stdout sizes {len(stock[1])} and {len(checked[1])}')
    return stock


def compare(stock, checked, clients, samples, work):
    probes = (stock / 'ffprobe', checked / 'ffprobe')
    fixtures = {name: data for name, data, *_ in chain(opus_inputs(stock, work), lacing_inputs(stock, work))}
    fixtures.update((family + '-chain', (samples / family / 'chained-meta.ogg').read_bytes())
                    for family in ('ogg-flac', 'ogg-opus', 'ogg-vorbis'))
    for name in ('bear.ogv', 'videotest.ogv', 'empty_theora_packets.ogv', 'intro-partial.opus'):
        fixtures[name] = (samples / 'ogg' / name).read_bytes()
    rows = []
    for name, data in fixtures.items():
        path = work / (name + '.ogg')
        path.write_bytes(data)
        for via, source, wire in (('file', path, None), ('pipe', 'pipe:0', data)):
            code, observation = compare_pair(probes, ['-v', 'error', '-f', 'ogg', '-show_streams',
                '-show_chapters', '-show_packets', '-show_data', '-of', 'json', source], wire)
            packets = json.loads(observation).get('packets', [])
            rows.append(dict(input=name, transport=via, exit=code, packets=len(packets)))
    seeks = []
    for name in ('one-per-page', 'ogg-flac-chain', 'ogg-opus-chain', 'ogg-vorbis-chain', 'bear.ogv'):
        path = work / (name + '.ogg')
        for flags in (0, 1, 4):
            for timestamp in (0, 43, 1920):
                code, trace = compare_pair(clients, [path, '0', str(timestamp), str(flags)])
                held = trace.partition(b'held\n')[2].partition(b'closed\n')
                if code or not held[1] or not held[0] or held[0] != held[2]:
                    raise ValueError(f'{name}: retained packet changed across close')
                seeks.append(dict(input=name, timestamp=timestamp, flags=flags, bytes=len(trace)))
    return {'observations': rows, 'seek_sessions': seeks}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('stock', 'checked', 'stock-client', 'checked-client', 'samples', 'report'):
        p.add_argument('--' + name, type=Path, required=True)
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = compare(args.stock.resolve(), args.checked.resolve(),
                         (args.stock_client.resolve(), args.checked_client.resolve()), args.samples, Path(tmp))
    args.report.write_text(json.dumps(result, indent=2) + '\n')
    print(f"{len(result['observations'])} file/pipe packet reports and {len(result['seek_sessions'])} seek sessions matched")
