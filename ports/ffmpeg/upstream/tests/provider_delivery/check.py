"""Qualify checked workers and a focused rebuild through FFmpeg's URL APIs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from dataclasses import replace
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import perf_counter
from unittest import TestCase

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
sys.path.insert(0, str(PORT))
from avformat.protocols.check import observer
from upstream.media_build import apply_patches, configure_providers, symbols
from upstream.packages.protocol_registry import package as registry
from upstream.packages.protocol_uri import package as uri
from upstream.packages.protocol_url_context import package as context
from upstream.provider_install import install

PACKAGES = (registry, uri, context)
CALLERS = {p.caller: p.roots for p in PACKAGES}
SUBSTITUTE = HERE / 'substitute.vive'


def substituted_registry():
    (unit, original), = registry.co_compiled
    (module, names, trusted), = original.groups
    predicate = 'url_registry_equal'
    groups = ((module, tuple(n for n in names if n != predicate), trusted),
              (SUBSTITUTE, (predicate,), ()))
    variant = replace(original, groups=groups, procedures={predicate: 'hide_protocol_class'})
    return replace(registry, co_compiled=((unit, variant),))


def negative_controls(target, manifest):
    case = TestCase()
    if manifest['delivery'] == 'external':
        missing = {uri.caller: [*uri.roots, 'missing_external']}
        with case.assertRaisesRegex(RuntimeError, 'missing_external'):
            symbols(target, 'vive', callers=missing, manifest=manifest)
    else:
        invalid = deepcopy(manifest)
        record = next(p for p in invalid['providers'] if p['feature'] == registry.feature)
        record['co_compiled'][0]['checked'] = str(target / 'different-generated-header.h')
        with case.assertRaisesRegex(ValueError, 'did not compile its checked input'):
            symbols(target, 'vive', callers=CALLERS, manifest=invalid)
        # This public alias is available to configure but has no call site in avio.c.
        unused = {context.caller: [*context.roots, 'url_context_scheme']}
        with case.assertRaisesRegex(ValueError, 'vive_url_context_scheme'):
            symbols(target, 'vive', callers=unused, manifest=manifest)


def object_times(target):
    return {path.relative_to(target).as_posix(): path.stat().st_mtime_ns
            for path in target.glob('lib*/**/*.o')}


def check(source: Path, core: Path, compiler: Path, cc: str, out: Path, jobs: int):
    out.mkdir(parents=True, exist_ok=True)
    src = out / 'src'
    if not src.exists():
        shutil.copytree(source, src, symlinks=True, ignore=shutil.ignore_patterns('.git'))
    features = {p.feature: p.upstream_patch for p in PACKAGES}
    apply_patches(source, src, out, features=features, patches=[PORT / p.patch for p in PACKAGES])
    flags = ['--disable-everything', '--disable-autodetect', '--disable-doc', '--disable-debug',
             '--disable-network', '--disable-programs', '--enable-avformat', '--enable-avcodec',
             '--enable-avutil', '--enable-protocol=file,data', f'--cc={cc}']
    if not shutil.which('nasm') and not shutil.which('yasm'):
        flags.append('--disable-x86asm')
    flags += configure_providers(src / 'configure', features, PACKAGES)
    data = out / 'input'
    data.write_bytes(b'Vive media')

    def build(delivery, edit=None):
        substitute = edit == 'substituted'
        target = out / delivery
        link = target / 'link'
        link.mkdir(parents=True, exist_ok=True)
        chosen = PACKAGES if edit is None else (substituted_registry() if substitute else registry,)
        before = object_times(target) if edit else {}
        start = perf_counter()
        manifest = install(chosen, PORT, link, compiler, cc, core / 'runtime', jobs,
                           delivery=delivery, incremental=True)
        installed = perf_counter()
        with (target / ((edit or 'compile') + '.log')).open('w') as log:
            env = dict(cwd=target, stdout=log, stderr=log, check=True)
            if not edit:
                subprocess.run([src / 'configure', *flags,
                                f'--extra-cflags=-I{link}/provider-headers',
                                f'--extra-ldflags=-L{link}'], **env)
            subprocess.run(['make', f'-j{jobs}', 'libavformat/libavformat.a',
                            'libavcodec/libavcodec.a', 'libavutil/libavutil.a'], **env)
        made = perf_counter()
        exe = observer(target, target / 'observe', link, cc, HERE / 'observe.c')
        observed = subprocess.check_output([exe, data], text=True).strip()
        end = perf_counter()
        expected = ('0' if substitute else '1') + ' http://host/z 10 4 Vive 0'
        assert observed == expected, (delivery, observed, expected)
        evidence = {}
        imports = symbols(target, 'vive', callers=CALLERS, manifest=manifest,
                          local_evidence=evidence, jobs=jobs)
        if delivery == 'external':
            assert not evidence, evidence
        else:
            assert set(evidence) == {registry.caller, context.caller}, evidence
            assert not imports[registry.caller] and not imports[context.caller], imports
        assert set(imports[uri.caller]) == {'vive_' + root for root in uri.roots}, imports
        report = {'observed': observed, 'imports': imports, 'co_compiled': evidence}
        if substitute:
            checked, = evidence[registry.caller]['inputs']
            entry = next(e for e in checked['interface']['exports'] if e['symbol'] == 'vive_url_registry_equal')
            assert any(w['procedure'] == 'hide_protocol_class' and Path(w['source']).resolve() == SUBSTITUTE
                       for w in entry['workers']), entry
        if edit:
            changed = [obj for obj, stamp in object_times(target).items() if before.get(obj) != stamp]
            assert changed == [registry.caller + '.o'], changed
            report['rebuild'] = {'objects': changed, 'total_objects': len(before),
                                 'edit_to_test_seconds': end - start, 'install_seconds': installed - start,
                                 'make_seconds': made - installed, 'probe_seconds': end - made}
        else:
            negative_controls(target, manifest)
        return report

    modes = ('external', 'co-compiled')
    with ThreadPoolExecutor() as pool:
        reports = dict(zip(modes, pool.map(build, modes)))
    for edit in ('substituted', 'restored'):
        reports[edit] = build('co-compiled', edit)
    (out / 'results.json').write_text(json.dumps(reports, indent=2) + '\n')
    print('Public URL lookup, resolved paths and file reads matched in both delivery modes. '
          'Replacing only the embedded predicate rebuilt protocols.o and hid the file protocol class. '
          'The audit rejected an unrelated dependency, an uncalled local alias and a missing external root.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source', required=True, type=Path)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--core', type=Path, default=PORT.parents[1] / 'core')
    p.add_argument('--native', type=Path)
    p.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    p.add_argument('-j', '--jobs', type=int, default=os.cpu_count() or 1)
    args = p.parse_args()
    core = args.core.resolve()
    check(args.source.resolve(), core, (args.native or core / '.lake/build/bin/nativeC').resolve(),
          args.cc, args.out.resolve(), args.jobs)
