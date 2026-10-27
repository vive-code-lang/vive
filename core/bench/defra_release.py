"""Reconstruct a release rustc link from the pinned db Cargo fingerprint."""
import json


def rust_command(rustc, target, db_build, direct, native_flags=()):
    release=target/'x86_64-unknown-linux-gnu/release'
    host=target/'release'
    fingerprint=json.loads((release/'.fingerprint'/db_build/'lib-db.json').read_text())
    cmd=[rustc,'--edition=2021','-Copt-level=3','-Ctarget-cpu=x86-64-v3','--target','x86_64-unknown-linux-gnu',
         '-Ldependency='+str(release/'deps'),'-Ldependency='+str(host/'deps'),
         '--extern','db='+str(release/'deps'/('lib'+db_build+'.rlib'))]
    for _,name,_,fp in fingerprint['deps']:
        if name not in direct:continue
        matches=[p for rel in (release,host) for p in (rel/'.fingerprint').glob('*/lib-'+name)
                 if p.read_text()==fp.to_bytes(8,'little').hex()]
        f,=matches
        extension='.so' if name=='async_trait' else '.rlib'
        dep=f.parents[2]/'deps'/('lib'+name+'-'+f.parent.name.rsplit('-',1)[1]+extension)
        cmd+=['--extern',name+'='+str(dep)]
    cmd.extend(native_flags)
    for rel in (release,host):
        cmd+=['-Lnative='+str(d) for d in sorted((rel/'build').glob('*/out')) if any(d.glob('*.a'))]
    return cmd
