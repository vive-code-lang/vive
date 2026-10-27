from pathlib import Path
import json, os, subprocess, sys, time
from importlib import import_module

root = Path('/tmp/xatu-vec-iter')
out = root/'back-static'
core = root/'core'
here = core/'bench/vector-iteration'
bin_dir = core/'.lake/build/bin'
sys.path.insert(0,str(core))
oracle = import_module('bench.vector-iteration.measure').digest
log = (out/'process.jsonl').open('x')
def run(args):
    args=list(map(str,args));s=time.time_ns();p=subprocess.Popen(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,cwd=out)
    mask=sorted(os.sched_getaffinity(p.pid));o,e=p.communicate()
    print(json.dumps(dict(args=args,pid=p.pid,start_ns=s,end_ns=time.time_ns(),mask=mask,status=p.returncode,stdout=o,stderr=e),separators=(',',':')),file=log,flush=True)
    assert p.returncode==0,(args,e)
    return o
common=(here/'iter_words.vive').read_text().replace('import workload.vive', 'import '+os.path.relpath(here/'workload.vive',out))
public=common.replace('  call vector_init<','  set mode 1\n  call vector_init<',1)
(out/'public.vive').write_text(public)
for arm in ('raw','direct'):
    src=common[:common.index('iterate:')]+'''iterate:
  set h 7
  set i 0
'''+('  compact.open cur vec\n' if arm=='raw' else '')+'''again:
  lt i n else exhausted
'''+('  compact.next_back cur item else bad_cur\n' if arm=='raw' else '  call vector_pop<word> vec item else bad_vec\n')+'''  ref.local ref item
  ref.hash H ref
  drop ref
  drop item
  mul h h 33
  add h h H
  add i i 1
  jump again
exhausted:
'''+('  call compact_finish<word> cur vec -> length length\nlength:\n' if arm=='raw' else '')+'''  buffer.len left vec
  mul h h 33
  add result h left
  drop vec
  return ok
'''+('bad_cur:\n  drop cur\n  return err\n' if arm=='raw' else '')+common[common.index('held:'):]
    src=src.replace('locals vec:Vector<word>', 'locals '+('cur:compact<word> ' if arm=='raw' else '')+'ref:ref<word> H:word h:word left:word vec:Vector<word>')
    (out/(arm+'.vive')).write_text(src)
cc=['/usr/bin/clang','-O3','-march=x86-64-v3','-std=c11']
run([*cc,'-DKERNEL=vive_iter_words','-c',core/'bench/owned-vector/driver.c','-o','vive-clock.o'])
programs={}
for arm in ('public','raw','direct'):
    src=out/(arm+'.vive')
    c=out/(arm+'.c')
    c.write_text(run([bin_dir/'nativeC','export',src,'iter_words_run','vive_iter_words']))
    run([*cc,'-DVIVE_OBSERVE=0','-I',core/'runtime','-c',c,'-o',arm+'.o'])
    run(['/usr/bin/clang','vive-clock.o',arm+'.o','-pthread','-lm','-ldl','-o',arm])
    for n in (0,1,2,16,32):
        r=json.loads(run([bin_dir/'nativeC','reference',src,'iter_words_run',n,1,'--fuel','5000000']))
        assert r=={'status':'ok','result':oracle('iter_words',n,1)},r
    programs[arm]=(out/arm,'vive_iter_words')
for arm in ('rust','cpp'):
    ext='rs' if arm=='rust' else 'cpp'
    text=(here/('controls.'+ext)).read_text().replace('walk(n, mode,','walk(n, 1,')
    text=text.replace('../owned-collections/word_hash.',os.path.relpath(core/'bench/owned-collections/word_hash',out)+'.')
    f=out/('fixed.'+ext);f.write_text(text)
    run([*cc,'-DKERNEL=run_iter_words','-c',core/'bench/owned-vector/driver.c','-o',arm+'-clock.o'])
    if arm=='rust':
        run(['/usr/local/bin/rustc','--edition=2021','--crate-type=staticlib','-Copt-level=3','-Cpanic=abort','-Ctarget-cpu=x86-64-v3',f,'-o','fixed.a'])
        run(['/usr/bin/clang',arm+'-clock.o','fixed.a','-pthread','-lm','-ldl','-o',arm])
    else:
        run(['/usr/bin/clang++','-O3','-march=x86-64-v3','-std=c++20','-c',f,'-o','fixed.o'])
        run(['/usr/bin/clang++',arm+'-clock.o','fixed.o','-pthread','-lm','-ldl','-o',arm])
    programs[arm]=(out/arm,'run_iter_words')
for arm,(exe,fun) in programs.items():
    for n in (0,1,2,4,16,32,4096,65536):
        o=run([exe,n,1,1]);assert int(o.split()[0])==oracle('iter_words',n,1)
    profile=out/(arm+'.callgrind')
    o=run(['valgrind','--tool=callgrind','--collect-atstart=no','--toggle-collect='+fun,'--cache-sim=no','--branch-sim=no','--callgrind-out-file='+str(profile),exe,65536,1,1])
    assert int(o.split()[0])==oracle('iter_words',65536,1)
    print(arm,next(l for l in profile.read_text().splitlines() if l.startswith('summary:')),flush=True)
