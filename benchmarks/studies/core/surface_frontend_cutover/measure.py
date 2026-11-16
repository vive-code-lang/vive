"""Time the supported frontend entry points and execute the same native interfaces across two revisions."""
import argparse
import ctypes
import itertools
import json
import random
import shutil
import statistics
import struct
import subprocess
import sys
import time
from pathlib import Path


HERE = Path(__file__).resolve().parent
WORD = ctypes.c_uint64
MAX = (1 << 64) - 1
PAETH = 'ports/ffmpeg/surface/paeth.vive'
STREAM = 'ports/defradb/surface/doc_stream_action.vive'
FRAME = 'core/std/byte_ranges.vive'
IMPORT = 'surface/authoring/modules/reuse/surface-modular/client1.vive'
PACKAGE = 'core/tests/integration/packages/mixed'
MEMBERS = {'standalone': 'paeth', 'core-file': 'doc_stream_action', 'framed': 'byte_extent'}
APP = '''[package]
name = "application"
version = "1"
[[module]]
name = "app"
surface = ["main.vive"]
[dependencies]
packets = {path = "../lib"}
[exports]
"app.test" = "vive_app_test"
'''


def timed(args, **kwargs):
    start = time.perf_counter_ns()
    proc = subprocess.run(args, capture_output=True, check=False, **kwargs)
    elapsed = time.perf_counter_ns() - start
    if proc.returncode:
        raise RuntimeError(f'{args} exited {proc.returncode}: {proc.stderr.decode()}')
    return elapsed, proc.stdout


def cpu():
    if sys.platform == 'darwin':
        return subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'], text=True).strip()
    return next(s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name'))


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def package_files(repo, fixture, dest):
    shutil.copytree(fixture/PACKAGE, dest/'lib')
    app = dest/'client'
    app.mkdir()
    (app/'vive.toml').write_text(APP)
    (app/'main.vive').write_text('module app; import packet as wire;\n'
        'pub test(view input:Bytes,i:wire.Word)->Bool { return wire.valid(input,i); }\n')
    return [repo/'vive','package'], app/'vive.toml', dest/'lib/policy.vive'


def package_stages(repo, fixture, out, rounds):
    tool, manifest, helper = package_files(repo, fixture, out/'source')
    before = helper.read_text()
    after = before.replace('value != 0', 'value == 0')
    if after == before:
        raise ValueError('private-body edit did not change the fixture')
    rows = []
    for trial in range(rounds):
        cache = out/f'cache-{trial}'
        helper.write_text(before)
        for step in ('cold', 'noop', 'edit'):
            if step == 'edit':
                helper.write_text(after)
            dest = out/(step+'.so')
            ns, output = timed([*tool,'build',manifest,'--cache',cache,'-o',dest])
            status = json.loads(output)
            rows.append(dict(trial=trial, stage=step, wall_ns=ns,
                checked=status['checked'], objects=status['objects'], cache_hit=status.get('cache_hit', False)))
    helper.write_text(before)
    for step in ('cold','edit'):
        packet = ctypes.CDLL(str(out/(step+'.so'))).vive_app_test
        packet.argtypes = [ctypes.c_void_p,ctypes.c_size_t,WORD,ctypes.POINTER(WORD)]
        packet.restype = ctypes.c_bool
        for src in (bytes(4), bytes(range(4)), b'hi'):
            result = WORD(0xBAD)
            expected = len(src) >= 4 and (bool(int.from_bytes(src,'little')) == (step=='cold'))
            if not packet(src,len(src),0,ctypes.byref(result)) or result.value != expected:
                raise ValueError((step,src,expected,result.value))
    return rows


def compile_native(root, profile, source, name, binary, library, clang):
    native = binary/'nativeC'
    unit = source
    if profile == 'standalone':
        unit = library.with_suffix('.vive')
        timed([root/'surface/vive','emit-core-export',source,'--entry',name,'--output',unit])
        name = 'surface_export'
    c = library.with_suffix('.c')
    ns, emitted = timed([native,'export',unit,name,'vive_case'])
    c.write_bytes(emitted)
    elapsed, _ = timed([clang,'-std=c11','-O3','-fPIC','-shared','-I',root/'core/runtime',c,'-o',library])
    return dict(core_export_ns=ns, clang_link_ns=elapsed)


def commands(repo, fixture):
    binary = repo/'core/.lake/build/bin'
    cli = repo/'surface/vive'
    return {
        'standalone-check': [cli,'check',fixture/PAETH],
        'standalone-api': [cli,'api',fixture/PAETH,'--entry','paeth'],
        'standalone-lower': [cli,'emit-core-export',fixture/PAETH,'--entry','paeth'],
        'imported-api': [cli,'api',fixture/IMPORT,'--entry','run'],
        'file-check': [binary/'vive','check',fixture/STREAM],
        'file-export': [binary/'nativeC','export',fixture/STREAM,'doc_stream_action','vive_case'],
        'framed-check': [binary/'vive','check',fixture/FRAME],
        'framed-export': [binary/'nativeC','export',fixture/FRAME,'byte_extent','vive_case'],
    }


def prepare(args):
    repo, fixture, out = args.checkout.resolve(),args.fixtures.resolve(),args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    binary = repo/'core/.lake/build/bin'
    recipes = commands(repo, fixture)
    stages = {k:[] for k in recipes}
    rng = random.Random(1598)
    for trial in range(args.rounds + 1):
        names = list(recipes)
        rng.shuffle(names)
        for name in names:
            ns, stdout = timed(recipes[name])
            if trial:
                stages[name].append(ns)
            elif name.endswith('-api'):
                save(out/(name+'.json'), json.loads(stdout))
    libraries = {}
    for profile, name in MEMBERS.items():
        source = fixture/{'standalone':PAETH,'core-file':STREAM,'framed':FRAME}[profile]
        libraries[profile] = compile_native(repo,profile,source,name,binary,out/(profile+'.so'),args.cc)
    pkg = out/'package'
    pkg.mkdir()
    builds = package_stages(repo,fixture,pkg,args.rounds)
    shutil.copyfile(pkg/'cold.so',out/'packet.so')
    result = dict(revision=args.revision, cpu=cpu(), clang=timed([args.cc,'--version'])[1].decode().splitlines()[0],
                  python=sys.version.split()[0], process_clocks_ns=stages, package=builds, native_build=libraries)
    save(out/'compile.json',result)
    print(json.dumps({k:round(statistics.median(s)/1e6,3) for k,s in stages.items()}),flush=True)
    print({k:round(statistics.median(r['wall_ns'] for r in builds if r['stage']==k)/1e6,3)
           for k in ('cold','noop','edit')},flush=True)


def cases(profile, rng):
    if profile == 'standalone':
        def paeth(a,b,c):
            if max(a,b,c)>255:
                return None
            p = a+b-c
            return min((a,b,c), key=lambda v: abs(p-v))
        for x in itertools.product((0,1,15,128,255,256,MAX), repeat=3):
            yield x, paeth(*x)
        for _ in range(2048):
            xs = tuple(rng.randrange(256) for _ in range(3))
            yield xs,paeth(*xs)
    elif profile == 'core-file':
        for event, live in itertools.product(range(7), range(4)):
            result = None if event>4 or live>1 else 0 if event<2 else 2 if event==4 else 1 if live else 2
            yield (event,live),result
    elif profile == 'framed':
        values = (0,1,2,3,64,127,128,4096,(1<<32)-1,1<<32,1<<63,MAX-1,MAX)
        for count,width,limit in itertools.product(values,repeat=3):
            yield (count,width,limit), count*width if width and count*width<=limit else None
    else:
        for n in (0,1,3,4,5,8,16,31,64):
            data = (b'\0\0\0\0\x01\x02\x03\xff' * 8)[:n]
            for i in [0,1,2,3,4,5,8,n,MAX]:
                yield (data,i),int(i+4<=n and any(data[i:i+4]))


def tape(profile, rng, shape):
    values = (0,1,2,3,15,31,63,127,128,254,255,256,257,(1<<32)-1,1<<32,1<<63,MAX)
    for i in range(256):
        if profile == 'standalone':
            yield (tuple(rng.randrange(256) for _ in range(3)) if shape=='typical'
                   else tuple(rng.choice(values) for _ in range(3))), b''
        elif profile == 'core-file':
            yield ((rng.randrange(5),rng.randrange(2)) if shape=='typical' else (rng.randrange(7),rng.randrange(4))), b''
        elif profile == 'framed':
            if shape=='typical':
                count,width=rng.randrange(65536),rng.choice((1,2,4,8,16,32))
                yield (count,width,count*width+rng.randrange(8)), b''
            else:
                yield tuple(rng.choice(values) for _ in range(3)), b''
        else:
            size = rng.choice((4,8,16,32,64) if shape=='typical' else (0,1,3,4,5,16,32))
            index = rng.randrange(size-3) if shape=='typical' else rng.choice((0,1,2,size,MAX))
            buf = bytes(size) if i%5==0 else rng.randbytes(size)
            yield (size,index),buf


def compare(args):
    before, after, out = args.before.resolve(),args.after.resolve(),args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    left,right=(json.loads((d/'compile.json').read_text()) for d in (before,after))
    if (left['cpu'],left['clang'])!=(right['cpu'],right['clang']):
        raise ValueError('paired native measurements require the same CPU and Clang')
    public_interfaces = ['standalone-api.json','imported-api.json']
    for api in public_interfaces:
        if json.loads((before/api).read_text())!=json.loads((after/api).read_text()):
            raise ValueError(f'public interface differs for {api}')
    driver=out/'time-native'
    runner=HERE.parent/'surface_lift/native.c'
    timed([args.cc,'-std=c11','-O3',runner,'-o',driver,*([] if sys.platform=='darwin' else ['-ldl'])])
    sys.path.insert(0,str(HERE.parents[3]))
    from benchmarks.studies.core.compiler_exports.mixed_packages import instructions
    results={}
    for profile, arity in [('standalone',3),('core-file',2),('framed',3),('packet',9)]:
        symbol='vive_app_test' if profile=='packet' else 'vive_case'
        libraries=[d/(profile+'.so') for d in (before,after)]
        functions=[]
        for lib in libraries:
            fn=getattr(ctypes.CDLL(str(lib)),symbol)
            fn.argtypes=([ctypes.c_void_p,ctypes.c_size_t,WORD] if profile=='packet' else [WORD]*arity)+[ctypes.POINTER(WORD)]
            fn.restype=ctypes.c_bool
            functions.append(fn)
        observed={'success':0,'refusal':0}
        for inputs,expected in cases(profile,random.Random(325)):
            args_=inputs if profile!='packet' else (inputs[0],len(inputs[0]),inputs[1])
            for fn in functions:
                result=WORD(0x123456789ABCDEF0)
                ok=fn(*args_,ctypes.byref(result))
                if ok!=(expected is not None) or result.value!=(expected if ok else 0x123456789ABCDEF0):
                    raise ValueError((profile,inputs,bool(ok),result.value,expected))
            observed['success' if expected is not None else 'refusal']+=1
        trials={}
        for shape in ('typical','boundary'):
            rows=list(tape(profile,random.Random(37),shape))
            words=[word for numbers,_ in rows for word in numbers]
            words_path=out/(profile+'-'+shape+'.words')
            words_path.write_bytes(struct.pack('='+str(len(words))+'Q',*words))
            bytes_path=words_path.with_suffix('.bytes')
            bytes_path.write_bytes(b''.join(b.ljust(256,b'\0') for _,b in rows))
            samples = []
            for images, rounds in [(libraries,(args.rounds+1)//2),(libraries[::-1],args.rounds//2)]:
                if not rounds:
                    continue
                _,result=timed([driver,*images,symbol,str(arity),words_path,str(rounds),str(args.calls),bytes_path])
                for line in result.splitlines():
                    pair=list(map(float,line.split()))
                    samples.append(pair if images[0]==libraries[0] else pair[::-1])
            trials[shape]=samples
        code=[instructions(library,out/(profile+'-'+arm+'.text')) for arm,library in zip(('before','after'),libraries)]
        results[profile]=dict(observed=observed, ns_per_call=trials, machine_code=dict(
            before_bytes=len(code[0]),after_bytes=len(code[1]),identical=code[0] == code[1]))
    save(out/'native.json', dict(cpu=left['cpu'], clang=left['clang'], before=left['revision'],after=right['revision'],
                                 calls=args.calls,rounds=args.rounds,matching_interfaces=public_interfaces,cases=results))
    print({k:{s:round(statistics.median(y/x for x,y in pairs),3) for s,pairs in v['ns_per_call'].items()}
           for k,v in results.items()})


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='action',required=True)
    arm=sub.add_parser('prepare')
    arm.add_argument('--checkout',type=Path,required=True)
    arm.add_argument('--fixtures',type=Path,required=True)
    arm.add_argument('--revision',required=True)
    arm.add_argument('--rounds',type=int,default=9)
    pair=sub.add_parser('compare')
    pair.add_argument('--before',type=Path,required=True)
    pair.add_argument('--after',type=Path,required=True)
    pair.add_argument('--rounds',type=int,default=61)
    pair.add_argument('--calls',type=int,default=250000)
    for command in (arm,pair):
        command.add_argument('--cc',default='clang')
        command.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    (prepare if args.action=='prepare' else compare)(args)


if __name__=='__main__':
    main()
