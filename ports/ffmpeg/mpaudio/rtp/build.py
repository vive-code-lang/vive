"""Compile the RFC 5219 receive and close callbacks."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ENTRIES = ('mpa_rtp_parse', 'mpa_rtp_close')


def objects(out, native, cc, runtime, *, emitted=None, flags=()):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE/'host.h', inc/'vive_mpa_rtp.h')
    shutil.copyfile(HERE/'adapter.h', inc/'vive_mpa_rtp_adapter.h')
    generated = emitted or out/'rtp'
    if emitted is None:
        generated.mkdir(exist_ok=True)
        module = HERE/'payload.vive'
        names = [word for entry in ENTRIES for word in (entry, 'vive_'+entry)]
        subprocess.run([native, 'export-many', module, generated, *names,
                        '--trust-foreign-module', module], check=True)
    units = []
    for entry in ENTRIES:
        source = generated/('vive_'+entry+'.c')
        obj = out/(entry+'.o')
        subprocess.run([cc, '-std=c11', '-O3', '-fPIC', *flags, '-I', runtime,
                        '-include', inc/'vive_mpa_rtp.h', '-c', source, '-o', obj], check=True)
        units.append(obj)
    return units


def library(out, native, cc, runtime, *, emitted=None, ar='ar'):
    units = objects(out, native, cc, runtime, emitted=emitted)
    archive = out/'libvive_mpa_rtp.a'
    subprocess.run([ar, 'rcs', archive, *units], check=True)
    return archive


if __name__ == '__main__':
    import argparse
    root = HERE.parents[3]
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--native', type=Path, default=root/'core/.lake/build/bin/nativeC')
    p.add_argument('--cc', default='cc')
    p.add_argument('--ar', default='ar')
    p.add_argument('--runtime', type=Path, default=root/'core/runtime')
    p.add_argument('--emitted', type=Path)
    args = p.parse_args()
    print(library(args.out, args.native, args.cc, args.runtime, emitted=args.emitted, ar=args.ar))
