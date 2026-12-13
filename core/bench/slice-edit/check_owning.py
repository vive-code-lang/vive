"""Exercise the owning Rust handle against the normally generated resident provider."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'linked-extract'))
from replay import run


def check(issuer,out,issuer_revision):
    out.mkdir()
    native=out/'native'
    cc,rust=os.environ['CC'],os.environ['RUSTC']
    version=run([rust,'--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    run([issuer/'.lake/build/bin/nativeOwn',HERE/'host.vive',HERE/'host.api','/dev/null',native])
    run([cc,'-std=c11','-I',issuer/'runtime',native/'geometry.c','-o',out/'geometry'])
    geometry=native/'geometry.txt'
    geometry.write_text(run([out/'geometry']))
    api=out/'api.rs'
    run(['python3',CORE/'tools/host_owned/render_rust.py','--thread-neutral-provider',native/'manifest.json',geometry,api])
    results={}
    for flavor,flags in [('release',['-O3','-march=x86-64-v3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        build=out/flavor
        build.mkdir()
        objects=[]
        for src in sorted(native.glob('*.c')):
            if src.name=='geometry.c':continue
            obj=build/(src.stem+'.o')
            run([cc,'-std=c11',*flags,'-I',issuer/'runtime','-c',src,'-o',obj])
            objects.append(obj)
        run(['ar','rcs',build/'libvive_host_owned.a',*objects])
        linker=['-Clinker='+cc]
        if flavor=='fatal':linker.extend(['-Cdefault-linker-libraries=yes','-Clink-arg=-fsanitize=address,undefined','-Clink-arg=-no-pie'])
        exe=build/'client'
        subprocess.run([rust,'--edition=2024','-O',*linker,HERE/'host_client.rs','-L','native='+str(build),
                        '-l','static=vive_host_owned','-o',exe],env=dict(os.environ,VIVE_HOST_OWNED_API=str(api)),check=True)
        results[flavor]=run([exe]).strip()
    assert results['release']==results['fatal']
    report=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),
                native_issuer=issuer_revision,native_issuer_path=str(issuer),rust=version,results=results,
                geometry=geometry.read_text().splitlines())
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report,flush=True)


if __name__=='__main__':
    check(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3])
