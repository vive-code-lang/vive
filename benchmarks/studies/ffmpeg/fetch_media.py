#!/usr/bin/env python3
"""Fetch the original public media required by a historical FFmpeg study."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile

FATE = 'https://fate-suite.ffmpeg.org/'
MIRROR = 'https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/'
VECTORS = 'https://chromium.googlesource.com/webm/vp8-test-vectors/+/8afcf0579a9d5221ff892dd197af21ac3d56962d/'
SAMPLES = 'historical/samples/'
PACKED = 'video/mpeg4/packed_bframes.avi'
VORBIS = 'vorbis/rc2-test2_small.ogg'
FLAC = 'ogg-flac/chained-meta.ogg'

MEDIA = {
    'daud': [(SAMPLES+'d-cinema/THX_Science_FLT_1920-partial.302',
              MIRROR+'audio/pcm_s24daud/THX_Science_FLT_1920-partial.wav')],
    'mpeg4-unpack': [(SAMPLES+PACKED, MIRROR+PACKED)],
    'ogg-flac': [(SAMPLES+FLAC, FATE+FLAC)],
    'ogg-vorbis': [(SAMPLES+VORBIS, FATE+VORBIS)],
    'cyuv': [(SAMPLES+file, FATE+file) for file in ('cyuv/cyuv.avi', 'auravision/SOUVIDEO.AVI')],
    'vp8': [(SAMPLES+'video/vp8/'+file, VECTORS+file+'?format=TEXT') for file in
            ('vp80-00-comprehensive-002.ivf', 'vp80-03-segmentation-1408.ivf')],
    'mp3': [('mpaudio-registered/samples/'+file, FATE+file) for file in
            ('mp3-conformance/compl.bit', 'mp3-conformance/he_44khz.bit')] +
           [('mpaudio-registered/samples/minimp3/l3-test45.bit',
             'https://raw.githubusercontent.com/lieff/minimp3/ea99364f61c14656440e8d77e9c233ccf3124633/'+'vectors/l3-test45.bit')],
    'webp': [('webp-lossless/reference/fate-suite/webp/'+file, FATE+'webp/'+file) for file in
             ('rgb_lossless.webp', 'dual_transform.webp', 'rgba_lossless.webp')],
}


# The fixed-DCT cohort uses the same FATE files and both minimp3 conformance streams.
MEDIA['mp3-synthesis'] = [*MEDIA['mp3'],(
    'mpaudio-registered/samples/minimp3/l3-he_mode.bit',
    'https://raw.githubusercontent.com/lieff/minimp3/ea99364f61c14656440e8d77e9c233ccf3124633/vectors/l3-he_mode.bit')]

def fetch(cache, entry):
    relative, url = entry
    path = cache/relative
    if path.is_file():
        return path
    data = subprocess.check_output(['curl','--fail','--silent','--show-error','--location',
                                    '--retry','2','--max-time','45',url])
    if url.endswith('?format=TEXT'):
        data = base64.b64decode(data)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        out.write(data)
    Path(out.name).replace(path)
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', nargs='+', choices=MEDIA)
    parser.add_argument('--cache', type=Path, required=True)
    args = parser.parse_args()
    entries = dict.fromkeys(entry for case in args.cases for entry in MEDIA[case])
    with ThreadPoolExecutor(max_workers=4) as pool:
        for path in pool.map(lambda entry: fetch(args.cache, entry), entries):
            print(f'{path} ({path.stat().st_size} bytes)')


if __name__ == '__main__':
    main()
