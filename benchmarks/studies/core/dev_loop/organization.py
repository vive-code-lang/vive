"""The protected Clang and reference clients from four source-organization trials."""
from functools import partial
import io
from pathlib import Path
import subprocess
import sys
import tarfile

from .clients import command

HERE = Path(__file__).resolve().parent
FAMILIES = {
    'foreign-parameters-admission': (('49819a41a','6b23f859e'), ('param-stock-admission','param-trial-admission')),
    'foreign-parameters-abi': (('49819a41a','6b23f859e'), ('param-stock-complete-abi','param-trial-complete-abi')),
    'foreign-slots-admission': (('f6b89aea9','18e0c7858'), ('slot-stock-admission','slot-trial-admission')),
    'foreign-slots-rename': (('f6b89aea9','18e0c7858'), ('slot-stock-slot','slot-trial-slot')),
    'worker-context-planning': (('cd285aeb2','034ec506c'), ('worker-stock-planning','worker-trial-planning')),
    'worker-joined-emission': (('cd285aeb2','034ec506c'), ('worker-stock-emission','worker-trial-emission')),
    'reference-memory-release': (('1cf238635','2863bb293'), ('reference-stock-release','reference-trial-release')),
}
HISTORICAL_COMPILERS = {
    '034ec506c': ('cd285aeb2', '034ec506c4b74b9ef994bfe8aef87938affe0adf', 'worker-functions.patch'),
    '2863bb293': ('1cf238635', '2863bb293e9817549d22bfd121976b69420fe4c6', 'reference-memory.patch'),
}


def protect(name, repo, root):
    if name == 'worker-context-planning':
        revision = '0e829a508'
        members = ['ports/ffmpeg/wavpack/encoder/residual.vive', 'ports/ffmpeg/wavpack/encoder/wv_encode_exports.h',
                   'ports/ffmpeg/wavpack/median.vive', 'core/std/bit_packer.vive', 'core/std/byte_io.vive']
    elif name == 'worker-joined-emission':
        revision = '66571d72b'
        members = ['core/bench/concurrency/joined-bytes']
    else:
        return
    target = root / 'protected'
    if (target / members[0]).exists():
        return
    target.mkdir(exist_ok=True)
    data = subprocess.check_output(['git', '-C', repo, 'archive', revision, '--', *members])
    with tarfile.open(fileobj=io.BytesIO(data)) as source:
        source.extractall(target, filter='data')


def foreign_views(root, out, cc, withdrawn, *, change_admission):
    core = root / 'core'; tools = core / '.lake/build/bin/nativeC'; cases = core / 'bench/foreign'
    read = cases / 'readonly-view'; write = cases / 'writable-view'
    def export(source, roots, label, refusal=None):
        pairs = [value for n in roots for value in (n, 'vive_' + n)]
        child = subprocess.run([tools,'export-local',source,*pairs,'--trust-foreign-module',source],capture_output=True)
        if child.returncode != int(refusal is not None) or (refusal and refusal.encode() not in child.stderr):
            raise RuntimeError((source,child.returncode,child.stderr.decode()))
        (out / label).write_bytes(child.stdout); (out / (label+'.err')).write_bytes(child.stderr)
    roots = ('direct','window','nested','reborrow','overlapping','reported')
    export(read/'views.vive', roots, 'views.h')
    obj, image = out/'native.o', out/'native'
    command([cc,'-std=c17','-O3','-I',out,'-I',core/'runtime','-c',read/'native.c','-o',obj]);command([cc,'-no-pie',obj,'-o',image])
    result=command([image]).decode().splitlines()
    early = change_admission and withdrawn
    diagnostic = 'only words or immutable byte inputs' if early else 'only words or byte views'
    export(HERE/'fixtures/foreign-invalid-span.vive', roots, 'invalid.c', diagnostic)
    export(write/'writes.vive', ('window','observed','split','separate'), 'writable.c', diagnostic if early else None)
    return dict(readonly_roots=list(roots), host=result, writable_refused=early, invalid_span=diagnostic)


def joined(root, out, cc, withdrawn):
    core = root / 'core'
    source = root / 'protected/core/bench/concurrency/joined-bytes'
    units = out / 'units'
    units.mkdir()
    roots = ('paint_split', 'read_split', 'joined_tail')
    pairs = [value for name in roots for value in (name, 'vive_' + name)]
    command([core / '.lake/build/bin/nativeC', 'export-many', source / 'fill.vive', units, *pairs])
    host = out / 'host'
    command([cc, '-std=c11', '-O3', '-pthread', '-I', core / 'runtime',
             *[units / ('vive_' + name + '.c') for name in roots], source / 'host.c',
             '-Wl,--wrap=pthread_create', '-o', host])
    return dict(roots=list(roots), host=command([host]).decode().splitlines())


def wavpack(root, out, cc, withdrawn):
    core=root/'core';enc=root/'protected/ports/ffmpeg/wavpack/encoder';units=out/'units';units.mkdir()
    command([core/'.lake/build/bin/nativeC','export-many',enc/'residual.vive',units,'wv_encode_words','vive_wv_encode_words'])
    obj=out/'encoder.o';command([cc,'-std=c11','-O3','-fPIC','-I',core/'runtime','-include',enc/'wv_encode_exports.h',
                                '-c',units/'vive_wv_encode_words.c','-o',obj])
    intact=out.parent/'intact/encoder.o'
    for label,source in [('base',intact),('trial',obj)]:
        command(['objcopy','--redefine-sym','vive_wv_encode_words='+label+'_encode',source,out/(label+'.o')])
    image=out/'compare';command([cc,'-std=c11','-O3',HERE/'fixtures/wavpack-compare.c',out/'base.o',out/'trial.o','-o',image]);
    return dict(root='wv_encode_words',host=command([image]).decode().splitlines())


def reference_release(root, out, cc, withdrawn):
    core=root/'core';program=core/'bench/resource/fault-stack/check.py'
    result=command([sys.executable,program,core,out/'client','--cc',cc,'--lean','lean'])
    return dict(host=result.decode().splitlines())


CLIENTS = {name: partial(foreign_views, change_admission=name!='foreign-slots-rename')
           for name in FAMILIES if name.startswith('foreign-')}
CLIENTS.update({'worker-context-planning':wavpack,'worker-joined-emission':joined,'reference-memory-release':reference_release})
