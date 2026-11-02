"""Run the measured strict IEEE maps and the FFmpeg checked-byte row controls."""
from pathlib import Path
from tempfile import TemporaryDirectory
import urllib.request

from benchmarks.studies.ffmpeg.sobel_frames.fixture import hd_inputs
from benchmarks.studies.ffmpeg.reservation_products.upstream import source as unpack_source
from benchmarks.toolchain_sources import issuer_lock
from .products import HERE, Invocation, cc, command, cxx

IEEE = HERE / 'fixtures/ieee'
BYTE = HERE / 'fixtures/byte'
ROOTS = ('roots32','roots64','inplace32','chain','quotient','dead','refused')
FP_ROLES = {'pre':'f916623e','new':'1ce99097','before':'before','after':'after'}
BYTE_ROLES = {'pre':'1ce99097','new':'1e800d26','before':'before','after':'after'}
FFMPEG = '239f2c733de417201d7ad3b3b8b0d9b63285b2b1'


def blend_sdk(products):
    cache = products.cache / 'ffmpeg-8.1.1'
    with issuer_lock(cache):
        cache.mkdir(parents=True, exist_ok=True)
        if not products.ffmpeg_source:
            archive = cache / (FFMPEG + '.tar.gz')
            if not archive.exists():
                with TemporaryDirectory(dir=cache) as scratch:
                    pending = Path(scratch) / 'upstream.tar.gz'
                    urllib.request.urlretrieve('https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/' + FFMPEG, pending)
                    pending.replace(archive)
            products.ffmpeg_source = unpack_source(archive, cache / 'source', [])
        if not products.ffmpeg_build:
            build = cache / 'configured'
            if not build.exists():
                with TemporaryDirectory(dir=cache) as scratch:
                    pending = Path(scratch) / 'build'
                    pending.mkdir()
                    command([products.ffmpeg_source / 'configure', '--disable-everything', '--disable-programs',
                             '--disable-doc', '--disable-autodetect', '--enable-filter=blend'], cwd=pending)
                    pending.rename(build)
            products.ffmpeg_build = build
    return products.ffmpeg_source, products.ffmpeg_build


def floating_library(products, family, role):
    core = products.core(role)
    units = [products.export(role,IEEE / 'lane-maps.vive',root,'vive_'+root) for root in ROOTS]
    def link(target):
        command([cc(family),'-std=c11','-O3','-fPIC','-shared','-mfma','-fno-math-errno',
                 '-I',core/'runtime',*units,'-lm','-o',target])
    return products.artifact(f'ieee/{role}/{family}-maps.so',link)


def floating_controls(products, family):
    runtime = products.core(FP_ROLES['pre']) / 'runtime'
    flags = ['-O3','-fPIC','-mfma','-fno-math-errno']
    def link(target):
        d=target.parent
        command([products.rustc,'--edition=2021','--crate-type=lib','-C','opt-level=3','-C','target-cpu=x86-64',
                 '-C','target-feature=+avx,+fma','--emit=obj',IEEE/'sqrt_control.rs','-o',d/'rust.o'])
        command([cxx(family),'-std=c++17',*flags,'-c',IEEE/'sqrt_controls.cc','-o',d/'cpp.o'])
        command([cc(family),'-std=c11',*flags,'-I',runtime,'-c',IEEE/'sqrt_abi.c','-o',d/'abi.o'])
        command([cxx(family),'-shared',d/'cpp.o',d/'abi.o',d/'rust.o','-lm','-o',target])
    return products.artifact(f'ieee/controls/{family}.so',link)


def ieee(products, row, full):
    family,root,mode,variant=row['family'],row['root'],row['mode'],row['variant']
    elements,loops=(8192,16) if full else (256,2)
    def build(target):
        command([cc(family),'-std=c11','-O2',f'-DELEMENTS={elements}',f'-DLOOPS={loops}',
                 IEEE/'typed_lane_cost.c','-ldl','-lm','-o',target])
    exe=products.artifact(f'ieee/clients/{family}-{elements}-{loops}',build)
    reference=floating_library(products,family,FP_ROLES['pre'])
    if variant in FP_ROLES:
        role=FP_ROLES[variant];library=floating_library(products,family,role);symbol='vive_'+root
    else:
        role=variant;library=floating_controls(products,family);symbol=variant+'_roots32'
    return Invocation([exe,reference,library,root,symbol,mode],elements*loops,'complete checked map elements',role)


def byte_library(products, family, role, operation):
    core=products.core(role)
    source,root,symbol=('multiview.vive','combine','vive_combine') if operation=='sum' else ('ordinary.vive','blend_xor','vive_blend_xor')
    unit=products.export(role,BYTE/source,root,symbol)
    def link(target):
        command([cc(family),'-std=c11','-O3','-mavx2','-fPIC','-shared','-I',core/'runtime',unit,'-o',target])
    return products.artifact(f'bytes/{role}/{family}-{root}.so',link)


def byte_controls(products,family):
    source,config=blend_sdk(products)
    runtime=products.core(BYTE_ROLES['pre'])/'runtime'
    flags=['-O3','-mavx2','-fPIC']
    def link(target):
        d=target.parent
        command(['nasm','-f','elf64','-I',str(source)+'/', '-I',str(source/'libavfilter/x86')+'/',
                 '-P',config/'config.asm',source/'libavfilter/x86/vf_blend.asm','-o',d/'blend.o'])
        command([products.rustc,'--edition=2021','--crate-type','lib','-C','opt-level=3','-C','target-cpu=x86-64',
                 '-C','target-feature=+avx2','--emit=obj',BYTE/'controls.rs','-o',d/'rust.o'])
        command([cc(family),'-std=c11',*flags,'-I',config,'-I',source,'-c',BYTE/'stock_blend.c','-o',d/'stock.o'])
        command([cc(family),'-std=c11',*flags,'-I',runtime,'-c',BYTE/'abi.c','-o',d/'abi.o'])
        command([cxx(family),'-std=c++17',*flags,'-c',BYTE/'controls.cc','-o',d/'cpp.o'])
        command([cxx(family),'-shared',d/'abi.o',d/'stock.o',d/'cpp.o',d/'rust.o',d/'blend.o','-lm','-o',target])
    return products.artifact(f'bytes/controls/{family}.so',link)


def byte_rows(products,row,rows):
    family,operation,variant=row['family'],row['operation'],row['variant']
    controls=byte_controls(products,family)
    raw,expected=hd_inputs(products.cache/'frames')
    def build(target):
        command([cc(family),'-std=c11','-O2',f'-DROW_COUNT={rows}',BYTE/'hd_cost.c','-ldl','-o',target])
    exe=products.artifact(f'bytes/clients/{family}-{rows}',build)
    if variant in BYTE_ROLES:
        role=BYTE_ROLES[variant];library=byte_library(products,family,role,operation)
        symbol='vive_combine' if operation=='sum' else 'vive_blend_xor'
    else:
        role=variant;library=controls;symbol='checked_'+variant
    return Invocation([exe,raw,expected,library,symbol,controls,operation],rows*1920,'complete prepared XOR or checked-sum pixels',role)
