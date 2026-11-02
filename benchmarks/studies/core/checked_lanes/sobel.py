"""Issue each original Sobel row under its measured floating-point and target policy."""
from dataclasses import dataclass, replace
from pathlib import Path

from benchmarks.source_patches import apply_patch
from benchmarks.studies.ffmpeg.sobel_frames import fixture
from .products import HERE, Invocation, cc, command, cxx, runtime_flags

ROWS = fixture.HERE / 'rows.vive'
HEADER = fixture.HERE / 'vive_sobel.h'
HOST = HERE / 'fixtures/hd_row.c'
QUICK = {
    'core-sobel-magnitude-lanes': ['22519/actual-clang-hd', '22519/emitted-clang', '22519/four-lanes-clang'],
    'core-sobel-stencil-policies': ['23229/compiler-stage-clang', '23229/cut-compiler-clang'],
    'core-sobel-fma-dispatch': ['23327/clang-generic-frozen','23327/clang-generic-dispatch','23405/clang-generic-dispatch'],
    'core-sobel-word-sinks': ['24538/held-row/ordinary-clang','24538/ordinary-clang','24725/committed-row/ordinary-clang'],
    'core-sobel-libm-policy': ['24887/held-ordinary-clang','24887/new-ordinary-clang','25260/row/new-ordinary-clang'],
}


@dataclass(frozen=True)
class Policy:
    issuer: str
    flags: tuple
    treatment: str | None = None


def historical(row):
    return Policy(row['issuer'], tuple(row['flags']), row.get('treatment'))


def defaults(study,rows):
    return [row for row in rows if row['id'] in QUICK[study]]


def shipping(study,rows):
    selected={}
    for row in rows:
        policy=historical(row)
        for role in ('before','after','cpp','rust'):
            key = f"{study}/{row['family']}/{'-'.join(flag[1:] for flag in policy.flags) or 'math-errno'}/{role}"
            selected.setdefault(key,{**row,'id':key,'shipping_role':role,'historical_parent':row['id']})
    return list(selected.values())


def checked_unit(products,policy):
    base=products.export(policy.issuer,ROWS,'sobel_icl','vive_sobel_icl_fma')
    if not policy.treatment: return base
    def render(target):
        working=target.parent/'row.c'
        working.write_bytes(base.read_bytes())
        apply_patch(target.parent,(HERE/'treatments'/(policy.treatment+'.patch')).read_bytes())
        working.replace(target)
    return products.artifact('treatments/'+policy.treatment+'.c',render)


def frame(products,row,rows, *, runtime=None, compiler_rt=None):
    policy=historical(row)
    if 'shipping_role' in row: policy=replace(policy,issuer=row['shipping_role'],treatment=None)
    family=row['family'];role=policy.issuer
    target='/'.join([family,role,policy.treatment or 'source','-'.join(f[1:] for f in policy.flags) or 'math-errno'])
    def compile_kernel(output):
        if role=='cpp':
            command([cxx(family),'-std=c++20','-O3','-fPIC','-ffp-contract=off',*policy.flags,'-c',HERE/'fixtures/sobel.cpp','-o',output])
        elif role=='rust':
            features='+avx,+fma' if '-mfma' in policy.flags else '-avx,-fma'
            if '-mavx2' in policy.flags: features+='+avx2'
            command([products.rustc,'--edition=2021','--crate-type=lib','-C','opt-level=3',
                     '-C','target-cpu=x86-64','-C','target-feature='+features,'-C','panic=abort',
                     '--emit=obj',HERE/'fixtures/sobel.rs','-o',output])
        else:
            source=checked_unit(products,policy)
            command([cc(family),'-std=c11','-O3','-fPIC',*policy.flags,'-I',products.core(role)/'runtime',
                     '-include',HEADER,'-c',source,'-o',output])
    kernel=products.artifact('sobel/'+target+'/row.o',compile_kernel)
    def link(output):
        linker = ['-no-pie'] if runtime else []
        if runtime:
            linker.extend(runtime_flags(family,runtime,compiler_rt))
        extent = [] if rows == fixture.HEIGHT-2 else [f'-DREPLAY_HEIGHT={rows+2}']
        command([cc(family),*linker,'-std=c11','-O2','-ffp-contract=off',*extent,
                 '-I',fixture.HERE,HOST,kernel,'-lm','-o',output])
    client = f'frame-{rows}' + ('-' + runtime if runtime else '')
    exe=products.artifact('sobel/'+target+'/'+client,link)
    raw,answer=fixture.hd_inputs(products.cache/'frames')
    return Invocation([exe,raw,answer],rows*(fixture.WIDTH-2),'complete Sobel row interior pixels',role)
