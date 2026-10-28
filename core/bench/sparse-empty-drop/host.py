"""Compile the existing Queue schema with the real provider geometry and a release-order observer."""
import argparse,os,struct,subprocess as sp,sys,tempfile
from pathlib import Path
def execute(c,tmp,san):
    rust=os.environ['RUSTC'];cc=os.environ['CC'];example=c/'examples/host_owned'
    raw=(example/'provider.rs').read_text()
    body='DROPS.fetch_add(1, SeqCst);';assert raw.count(body)==1
    src=tmp/'provider.rs'
    src.write_text(raw.replace(body,body+' DROP_IDS.lock().unwrap().push(self.id);')+
        '\nstatic DROP_IDS: std::sync::Mutex<Vec<u64>> = std::sync::Mutex::new(Vec::new());\n'
        'pub fn take_drop_ids()->Vec<u64> { std::mem::take(&mut *DROP_IDS.lock().unwrap()) }\n')
    sp.run([rust,'--edition=2024','-O','--crate-name','host_owned_example','--crate-type','rlib','--emit=obj,link',
            src,'--out-dir',tmp],check=True)
    geometry=tmp/'host.bin';sp.run(['objcopy','--dump-section',f'.vive_host_geometry={geometry}',tmp/'host_owned_example.o'],check=True)
    size,align=struct.unpack('<QQ',geometry.read_bytes());meta=tmp/'host.txt';meta.write_text(f"HostValue {example/'owners.vive'} host_owned_example::Value {size} {align} vive_example_drop_value\n")
    native=tmp/'native';sp.run([c/'.lake/build/bin/nativeOwn',example/'owners.vive',example/'owners.api',meta,native],check=True)
    sp.run([cc,'-std=c11','-O2','-I',c/'runtime',native/'geometry.c','-o',tmp/'geometry'],check=True)
    (native/'geometry.txt').write_bytes(sp.check_output([tmp/'geometry']));api=tmp/'api.rs'
    sp.run([sys.executable,c/'tools/host_owned/render_rust.py','--thread-neutral-provider',native/'manifest.json',native/'geometry.txt',api],check=True)
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if san else []
    objs=[]
    for unit in sorted(native.glob('*.c')):
        if unit.name=='geometry.c':continue
        obj=unit.with_suffix('.o');sp.run([cc,'-std=c11','-O2',*flags,'-I',c/'runtime','-c',unit,'-o',obj],check=True);objs.append(obj)
    sp.run(['ar','rcs',native/'libsubject.a',*objs],check=True)
    driver=c/'bench/sparse-empty-drop/host.rs'
    links=['-C','link-arg=-lasan','-C','link-arg=-lubsan'] if san else []
    sp.run([rust,'--edition=2024','-O','--extern',f'host_owned_example={tmp}/libhost_owned_example.rlib',driver,'-L',f'native={native}','-l','static=subject',*links,'-o',tmp/'host'],
           env=os.environ|{'VIVE_HOST_OWNED_API':str(api)},check=True)
    env=os.environ.copy()
    if san:env.update(LD_PRELOAD=sp.check_output([cc,'-print-file-name=libasan.so'],text=True).strip(),ASAN_OPTIONS='detect_leaks=1:halt_on_error=1:abort_on_error=1',UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1')
    sp.run([tmp/'host'],env=env,check=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('core',type=Path);a.add_argument('--sanitize',action='store_true');args=a.parse_args()
    with tempfile.TemporaryDirectory() as d:execute(args.core,Path(d),args.sanitize)
