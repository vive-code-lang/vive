#!/usr/bin/env python3
"""Hold the registered FFmpeg objects fixed and reissue their PCM rechunk provider."""
import argparse
from filecmp import cmp
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from provider_link import relink_provider

spec = importlib.util.spec_from_file_location('pcm_rechunk_prepare', HERE / 'prepare.py')
prepare = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prepare)
REVISIONS = {'before': 'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
             'after': 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}
PROCEDURES = [prepare.PORT / 'filter.vive', prepare.PORT / 'policy.vive']
DEPENDENCIES = [Path('ports/ffmpeg/avutil/time/time.vive'), Path('ports/ffmpeg/avutil/rational/reduce.vive')]


def reissue_source(source, destination):
    # The public frontend migration removes these two builtin import declarations.
    for path in PROCEDURES + DEPENDENCIES:
        text = (source / path).read_text()
        if path in DEPENDENCIES:
            text = text.replace('import storage\n', '', 1)
        out = destination / path
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache', type=Path, required=True)
    p.add_argument('--repo', type=Path, default=prepare.ROOT)
    p.add_argument('--before-core', type=Path, help='prepared b5df8260c Core')
    p.add_argument('--after-core', type=Path, help='prepared c6014b6e7 Core')
    p.add_argument('--cc', default='clang')
    p.add_argument('--lake', default='lake')
    a = p.parse_args()
    cache = a.cache.resolve()
    source = cache / 'historical/sources/pcm-rechunk'
    sdk = cache / 'historical/pcm-rechunk/vive'
    spec = importlib.util.spec_from_file_location('original_rechunk_builder', source / prepare.PORT / 'build.py')
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    dest = cache / 'historical/pcm-rechunk-unification'
    dest.mkdir(parents=True, exist_ok=True)
    receipt = {'ffmpeg_revision': prepare.FFMPEG, 'provider_revision': prepare.PROVIDER,
               'reissued_procedures': [str(p) for p in PROCEDURES],
               'after_builtin_import_removed_from': [str(p) for p in DEPENDENCIES], 'arms': {}}
    with tempfile.TemporaryDirectory(prefix='pcm-rechunk-source-') as temp:
        normalized = Path(temp)
        reissue_source(source, normalized)
        for arm, supplied in (('before', a.before_core), ('after', a.after_core)):
            clock = perf_counter()
            core = supplied.resolve() if supplied else prepare.stage(
                a.repo, cache / 'historical/sources' / ('pcm-rechunk-' + arm + '-issuer'),
                REVISIONS[arm], prepare.COMPILER) / 'core'
            native = core / '.lake/build/bin/nativeC'
            if not native.is_file():
                subprocess.run([a.lake, 'build', 'nativeC'], cwd=core, check=True)
            target = dest / arm
            provider = source if arm == 'before' else normalized
            library = builder.library(target / 'link', core, a.cc, native, source=provider / prepare.PORT)
            with (target / 'link.log').open('w') as log:
                program = relink_provider(sdk, library, target / 'ffmpeg', log=log)
            receipt['arms'][arm] = {'issuer': REVISIONS[arm], 'executable_bytes': program.stat().st_size,
                                    'provider_bytes': library.stat().st_size,
                                    'preparation_seconds': perf_counter() - clock}
    products = ['ffmpeg', 'ffmpeg_g', 'link/' + library.name]
    products.extend('link/vive_' + name + '.o' for names in builder.EXPORTS.values() for name in names)
    receipt['before_after_byte_identity'] = {
        name: cmp(dest / 'before' / name, dest / 'after' / name, shallow=False) for name in products}
    (dest / 'setup.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
