"""Matched checked arithmetic kernels. Results cannot establish application or Defra parity."""
import ctypes
import gzip
import hashlib
import json
import os
import platform
import random
import shutil
import statistics
import subprocess
import time
from pathlib import Path
from compiler import build, compile_source, Diagnostic, native_link_flags

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'experiments/out'


def environment():
    versions = {}
    for tool in ('rustc', 'clang', 'node', 'python3'):
        if shutil.which(tool):
            versions[tool] = subprocess.check_output([tool, '--version'], text=True).splitlines()[0]
    model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), 'unknown') if Path('/proc/cpuinfo').exists() else 'unknown'
    return dict(platform=platform.platform(), cpu_model=model, logical_cpus=os.cpu_count(),
                affinity_cpus=len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else None, versions=versions)


def inspect(path):
    raw = path.read_bytes()
    dynamic = subprocess.run(['readelf', '-d', str(path)], capture_output=True, text=True).stdout if path.suffix == '.so' and shutil.which('readelf') else ''
    dependencies = [line.strip() for line in dynamic.splitlines() if 'NEEDED' in line]
    return dict(path=str(path.relative_to(ROOT)), bytes=len(raw), gzip_transfer_bytes=len(gzip.compress(raw, mtime=0)),
                sha256=hashlib.sha256(raw).hexdigest(), dt_needed=dependencies)


def run():
    OUT.mkdir(exist_ok=True)
    source = ROOT / 'examples/prototype/kernel.vive'
    sample_rng = random.Random(1447)
    inputs = [-1, 0, 1, 2, 10, 97, 10000] + [sample_rng.randrange(0, 1000) for _ in range(20)]
    expected = [0 if n < 0 else n * (n-1) * (2*n-1) // 6 for n in inputs]
    artifacts, builds, unrun = [], [], []
    for profile in ('dev', 'size', 'speed'):
        for target in ('native', 'wasm'):
            suffix = '.so' if target == 'native' else '.wasm'
            path = OUT / ('vive-' + profile + suffix)
            try:
                timings = []
                for _ in range(3):
                    start = time.perf_counter(); result = build(source, target, profile, path); timings.append(time.perf_counter()-start)
                builds.append(dict(profile=profile, target=target, check_emit_and_clang_seconds=timings,
                                   median_seconds=statistics.median(timings), command=result['command']))
                item = inspect(path); item.update(language='Vive arithmetic subset via C', profile=profile, target=target)
                if target == 'native':
                    library = ctypes.CDLL(str(path)); function = library.bl_fn_kernel
                    function.argtypes = [ctypes.c_longlong]; function.restype = ctypes.c_longlong
                    actual = [function(n) for n in inputs]
                else:
                    js = "const fs=require('fs');WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance})=>console.log(JSON.stringify(JSON.parse(process.argv[2]).map(n=>String(instance.exports.bl_fn_kernel(BigInt(n)))))));"
                    actual = [int(x) for x in json.loads(subprocess.check_output(['node', '-e', js, str(path), json.dumps(inputs)], text=True))]
                assert actual == expected
                item['independent_fixtures_passed'] = len(inputs); artifacts.append(item)
                if profile == 'size':
                    unstripped = OUT / ('vive-size-unstripped' + suffix)
                    command = [arg for arg in result['command'] if arg != '-Wl,--strip-all']
                    command[-1] = str(unstripped)
                    subprocess.run(command, check=True, capture_output=True)
                    raw = inspect(unstripped); raw.update(language=item['language'], profile='size-unstripped', target=target)
                    artifacts.append(raw)
            except (Diagnostic, OSError, subprocess.CalledProcessError) as error:
                unrun.append(dict(target=target, profile=profile, reason=str(error)))
    asm = 'ud2' if platform.machine() == 'x86_64' else ('brk #0' if platform.machine() in ('aarch64', 'arm64') else None)
    if shutil.which('rustc') and asm:
        rust = OUT / 'baseline.rs'
        rust.write_text('''#![no_std]
use core::panic::PanicInfo;
#[panic_handler]
fn panic(_: &PanicInfo) -> ! { unsafe { core::arch::asm!("''' + asm + '''", options(noreturn)); } }
#[no_mangle]
pub extern "C" fn bl_fn_square(n: i64) -> i64 { n.checked_mul(n).unwrap() }
#[no_mangle]
pub extern "C" fn bl_fn_kernel(n: i64) -> i64 {
    if n < 0 { return 0; }
    let mut total: i64 = 0;
    let mut i: i64 = 0;
    while i < n { total = total.checked_add(bl_fn_square(i)).unwrap(); i = i.checked_add(1).unwrap(); }
    total
}
''')
        target = OUT / 'rust-size.so'
        command = ['rustc', '--edition=2021', '--crate-type=cdylib', str(rust), '-C','linker=clang', '-C', 'panic=abort', '-C', 'overflow-checks=on',
                   '-C', 'opt-level=z', '-C', 'lto=fat', '-C', 'codegen-units=1', '-C', 'strip=symbols','-C','force-unwind-tables=yes',
                   '-C', 'link-arg=-nostdlib']
        for flag in native_link_flags():command+=['-C','link-arg='+flag]
        command+=['-o',str(target)]
        try:
            start=time.perf_counter();attempts=[]
            for level in ('3','s','z'):
                candidate=target.with_name('rust-size-opt'+level+'.so')
                invocation=['opt-level='+level if arg=='opt-level=z' else arg for arg in command]
                invocation[-1]=str(candidate);tick=time.perf_counter();subprocess.run(invocation,check=True,capture_output=True)
                attempts.append(dict(optimization=level,bytes=candidate.stat().st_size,seconds=time.perf_counter()-tick,command=invocation,path=str(candidate)))
            selected=min(range(len(attempts)),key=lambda i:(attempts[i]['bytes'],i))
            shutil.copy2(attempts[selected]['path'],target);command=attempts[selected]['command'];elapsed=time.perf_counter()-start
            lib = ctypes.CDLL(str(target)); fn = lib.bl_fn_kernel; fn.argtypes = [ctypes.c_longlong]; fn.restype = ctypes.c_longlong
            assert [fn(n) for n in inputs] == expected
            item = inspect(target); item.update(language='Rust no_std checked reference', profile='size', target='native',
                                               command=command, build_seconds=elapsed,backend_attempts=attempts,
                                               independent_fixtures_passed=len(inputs))
            artifacts.append(item)
        except (subprocess.CalledProcessError, OSError) as error:
            unrun.append(dict(target='Rust native', reason=str(error), stderr=getattr(error, 'stderr', b'').decode(errors='replace')[:1200]))
    unrun += [dict(target='Rust Wasm', reason='Cross-target baseline not run; no target install performed'),
              dict(target='Full DefraDB', reason='No Vive database port; pinned Rust requires rust-version 1.98, installed rustc is 1.87'),
              dict(target='Startup/peak-memory/throughput', reason='Kernel behavior and artifact sizes only; no representative application timing study'),
              dict(target='Windows/macOS/ARM64/WASI/components', reason='Not executed in this Linux-host experiment')]
    return dict(scope='checked pure arithmetic kernels; shared libraries are not complete application executables',
                environment=environment(), inputs=inputs, expected=expected, source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                artifacts=artifacts, build_runs=builds, unrun=unrun,
                limitations=['C bridge delegates optimization to Clang', 'Compiler binaries and host loaders are excluded from kernel bytes',
                             'Native libraries have no DT_NEEDED entries where inspected, but still require a loader/host',
                             'No complete deployment-footprint or universal size-superiority conclusion'])
