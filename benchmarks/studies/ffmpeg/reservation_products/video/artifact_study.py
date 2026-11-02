#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure the actual JPEG-LS, VP8 and CYUV products and validate registered JPEG-LS output."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from original_artifacts import extent, PROFILES

ROOT = Path(__file__).resolve().parents[5]
RECEIPTS = {
    'golomb': 'aee1cbbf4:ports/ffmpeg/mjpeg/jpegls_golomb/linux.json',
    'elf': '9afe47673:ports/ffmpeg/mjpeg/jpegls_sample/public-linux.json',
    'vp8': '64e5a9889:ports/ffmpeg/vp8/results/decoder-native-residuals-packed-linux.json',
    'cyuv': '79a79d79d:ports/ffmpeg/cyuv/qualification.json',
}


def historical(kind, repo, supplied):
    if supplied:
        data = json.loads(supplied.read_text())
    elif kind == 'vp8':
        receipt = Path(__file__).with_name('results') / 'vp8-coeff-artifacts.json.gz'
        with gzip.open(receipt, 'rt') as file:
            return json.load(file)['historical']
    else:
        data = json.loads(subprocess.check_output(['git', '-C', repo, 'show', RECEIPTS[kind]]))
    if kind == 'vp8':
        return {arm: {'symbol_bytes': data['abi'][arm + '_export_text_bytes']}
                for arm in ('control', 'selected')}
    return data


def exported(directory, unit, symbol):
    return {'generated_c_bytes': (directory / (unit + '.c')).stat().st_size,
            **extent(directory / (unit + '.o'), symbol)}


def artifacts(kind, root, original):
    values = {}
    if kind == 'golomb':
        for profile, expected in original['named_source_replay'].items():
            directory = root / 'exports' / ('golomb-' + profile)
            values[profile] = {n: exported(directory, n, n) for n in expected}
        return values, original['named_source_replay']
    if kind == 'vp8':
        for arm in ('control', 'selected'):
            directory = root / 'exports' / ('vp8-' + arm)
            values[arm] = exported(directory, 'vp8_decode_coefficients', 'vive_vp8_decode_coefficients')
        return values, original
    for label in ('r20-original', 'public'):
        directory = root / 'exports' / ('cyuv-' + label)
        row = exported(directory, 'vive_cyuv_row', 'vive_cyuv_row')
        archive, = directory.glob('*.a')
        values[label] = {'row_object_bytes': row['object_bytes'], 'row_text_section_bytes': row['text_bytes'],
                         'exported_row_symbol_bytes': row['symbol_bytes'], 'static_archive_bytes': archive.stat().st_size}
    issuers = original['external_codegen']['issuers']
    return values, {'r20-original': issuers['918b011b'], 'public': issuers['c6a2bfdc']}


def jpeg(root, media, charls, original):
    grayscale, color = media / '4.jls', media / 't8c2e0.jls'
    oracle = subprocess.check_output([charls, color, '0'])
    controls = {}
    values = {}
    for name in PROFILES:
        directory = root / 'elf' / name / 'build'
        tool, probe = directory / 'ffmpeg', directory / 'ffprobe'
        values[name] = {p.name: p.stat().st_size for p in (tool, probe)}
        data = {}
        for film in (grayscale, color):
            metadata = json.loads(subprocess.check_output([probe, '-v', 'error', '-show_entries',
                'stream=codec_name,width,height,pix_fmt', '-of', 'json', film]))
            pixels = subprocess.check_output([tool, '-nostdin', '-v', 'error', '-threads', '1',
                '-flags', '+bitexact', '-i', film, '-threads:v', '1', '-pix_fmt', 'rgb24',
                '-c:v', 'rawvideo', '-f', 'rawvideo', 'pipe:1'])
            stream, = metadata['streams']
            if stream['codec_name'] != 'jpegls' or len(pixels) != stream['width'] * stream['height'] * 3:
                raise ValueError(f'{name}/{film.name} did not produce a complete JPEG-LS frame')
            if film == grayscale or name.endswith('stock'):
                reference = controls.setdefault(film.name, pixels)
            else:
                reference = oracle
            if pixels != reference:
                raise ValueError(f'{name}/{film.name} differs from its complete reference frame')
            data[film.name] = {'active_bytes': len(pixels), 'crc32': f'{zlib.crc32(pixels):08x}',
                               'metadata': stream, 'agrees_with_charls': pixels == oracle if film == color else None}
        controls[name] = data
    return values, {k: {n: p['elf_bytes'] for n, p in v['programs'].items()}
                    for k, v in original['profiles'].items()}, {n: controls[n] for n in PROFILES}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind', choices=RECEIPTS)
    p.add_argument('--root', type=Path, default=Path(os.environ.get('VIVE_VIDEO_ARTIFACTS',
                   str(ROOT / '.research-cache/ffmpeg/historical/video-artifacts'))))
    p.add_argument('--repo', type=Path, default=ROOT)
    p.add_argument('--original', type=Path, help='exact historical JSON if its Git object is offline')
    p.add_argument('--media', type=Path, help='qualified FFmpeg video corpus from video/media.py')
    p.add_argument('--charls', type=Path, help='independent CharLS 2.4.2 sample client')
    p.add_argument('--output', type=Path)
    args = p.parse_args()
    source = RECEIPTS[args.kind]
    original = historical(args.kind, args.repo, args.original)
    report = {'original_source': source, 'kind': args.kind}
    if args.kind == 'elf':
        if not args.media or not args.charls:
            p.error('ELF qualification needs --media and the independently built --charls client')
        values, expected, outputs = jpeg(args.root, args.media, args.charls, original)
        report['outputs'] = outputs
    else:
        values, expected = artifacts(args.kind, args.root, original)
    report['measured'] = values
    report['historical'] = expected
    if args.kind == 'golomb':
        original_exports = {}
        for profile, rows in expected.items():
            directory = args.root / 'exports' / ('original-golomb-' + profile)
            original_exports[profile] = {n: exported(directory, n, n) for n in rows}
        report['original_issuer'] = '499b83af58be886e1549300a268813d8946f7f5e'
        report['original_issuer_measured'] = original_exports
    if args.kind == 'cyuv':
        report['pointer_issuer'] = '918b011b5e1ef1bf6af0a68b384463524dcb675a'
    text = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
