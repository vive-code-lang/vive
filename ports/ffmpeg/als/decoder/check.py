"""Compare the pinned MPEG-4 ALS decoder and its registered Surface replacement."""
import argparse
import binascii
import json
from pathlib import Path
import subprocess


def run(build, exe, args):
    return subprocess.run([build / exe, '-v', 'error', *args], capture_output=True)


def check(stock, checked, samples):
    rows = []
    corpus = samples / 'lossless-audio'
    names = [f'als_{n:02}_2ch48k16b.mp4' for n in range(6)]
    names.extend(('als_07_2ch192k32bF.mp4', 'als_09_512ch2k16b.mp4'))
    for name in names:
        path = corpus / name
        header = ['-select_streams','a:0','-show_entries',
                  'stream=sample_fmt,sample_rate,channels,bits_per_raw_sample','-of','json',path]
        probes = [run(build, 'ffprobe', header) for build in (stock, checked)]
        for probe in probes:
            probe.check_returncode()
        info, other = [json.loads(probe.stdout)['streams'][0] for probe in probes]
        if info != other:
            raise ValueError((path, info, other))
        output = {'s16':'s16le', 's32':'s32le', 'flt':'f32le'}[info['sample_fmt']]
        for flags in ([], ['-err_detect','crccheck+explode']):
            for fmt in (output, 'framecrc'):
                args = ['-nostdin', *flags, '-i', path, '-map','0:a:0','-f',fmt,'pipe:1']
                original, actual = [run(b, 'ffmpeg', args) for b in (stock, checked)]
                if name == 'als_07_2ch192k32bF.mp4':
                    # This older floating dialect carries the CRC of the original
                    # interleaved IEEE samples. The original FFmpeg decoder emits
                    # the wrong sample bits and conceals its final CRC failure.
                    metadata = run(stock, 'ffprobe', ['-select_streams','a:0','-show_data',
                                                     '-show_entries','stream=extradata','-of','json',path])
                    metadata.check_returncode()
                    lines = json.loads(metadata.stdout)['streams'][0]['extradata'].strip().splitlines()
                    extra = b''.join(bytes.fromhex(line.split(':',1)[1].split('  ',1)[0]) for line in lines)
                    expected_crc = int.from_bytes(extra[-4:],'big')
                    if actual.returncode or actual.stderr:
                        raise ValueError((name, actual.returncode, actual.stderr[:280]))
                    if fmt == output:
                        digest = binascii.crc32(actual.stdout)
                        if digest != expected_crc:
                            raise ValueError((name, fmt, digest, expected_crc))
                    elif not flags:
                        legacy_frames = actual.stdout
                    elif actual.stdout != legacy_frames:
                        raise ValueError((name,'frame boundaries changed under CRC checking'))
                else:
                    if (original.returncode,original.stdout) != (actual.returncode,actual.stdout):
                        raise ValueError((path, flags, fmt, original.returncode, actual.returncode,
                                          len(original.stdout), len(actual.stdout), actual.stderr[:400]))
                    if not flags:
                        original.check_returncode()
                rows.append({'file':path.name, 'crc_check':bool(flags), 'format':fmt, 'exit':actual.returncode,
                             'bytes':len(actual.stdout), 'stock_exit':original.returncode, 'stock_bytes':len(original.stdout),
                             'stock_equal':original.stdout==actual.stdout, 'stream':info})
    return rows


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ['stock','checked','samples']:
        cli.add_argument('--'+name, type=Path, required=True)
    cli.add_argument('--output', type=Path)
    a = cli.parse_args()
    results = check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve())
    if a.output:
        a.output.write_text(json.dumps(results,indent=2)+'\n')
    print(f'{len(results)} registered ALS PCM and frame checksum comparisons across 8 inputs')
