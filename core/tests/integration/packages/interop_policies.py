"""Switch implementations behind unchanged callers, then pack and replay the library."""
import ctypes
import shutil

from check import HERE, invoke, run

CASES = [(b'',0,0),(bytes.fromhex('00000000'),0,0),(bytes.fromhex('01000000'),0,1),
         (bytes.fromhex('00000001ff'),1,1),(b'abcd',1,0),(b'abcd',(1<<64)-1,0)]


def native(library, symbol, cases):
    fn = getattr(ctypes.CDLL(str(library)),symbol)
    fn.argtypes = [ctypes.c_void_p,ctypes.c_size_t,ctypes.c_uint64,ctypes.POINTER(ctypes.c_uint64)]
    fn.restype = ctypes.c_bool
    for data,index,expected in cases:
        result = ctypes.c_uint64(99)
        assert fn(data,len(data),index,ctypes.byref(result)) and result.value == expected, (data,index,result.value)


def policies(tmp):
    p=tmp/'lib'
    shutil.copytree(HERE / 'mixed', p)
    cache=tmp/'cache'
    manifest=p/'vive.toml'
    writable=p/'policy-core.vive'
    untouched=(p/'client.vive').read_bytes()
    # A reborrow names the public input even when the Core worker renames it.
    original=manifest.read_text()+'''\n"packet.valid" = "vive_valid"
[native.reborrow]
vive_valid = ["input"]
'''
    writable.write_text(writable.read_text().replace('input','row'))
    core=original.replace('"reader.vive",','"policy-core.vive", "reader.vive",').replace('["policy.vive"]','[]')
    consumer=tmp/'consumer'
    consumer.mkdir()
    app_manifest='''[package]
language="1"
name="application"
version="1"
[[module]]
name="app"
surface=["main.vive"]
[dependencies]
packets={path="../lib"}
[exports]
"app.test"="vive_app_test"
'''
    (consumer/'main.vive').write_text('module app; import packet as wire;\n'
        'pub test(view input:Bytes,i:wire.Word)->Bool { return wire.valid(input,i); }\n')
    (consumer/'vive.toml').write_text(app_manifest)
    for name,config in [('surface',original),('core',core)]:
        manifest.write_text(config)
        library=tmp/(name+'.so')
        invoke(p, cache, 'build', '-o', library)
        native(library,'vive_packet_accept',CASES)
        for data,i,v in CASES:
            observed = invoke(p, cache, 'run', '--entry', 'packet.accept', '--inputs', 'hex:'+data.hex(), str(i))
            assert observed=={'status':'ok','result':v},observed
        public = invoke(p, cache, 'interface')['modules']
        if name=='surface':
            initial=public
        else:
            assert public==initial
        out=tmp/('app-'+name+'.so')
        invoke(consumer, cache, 'build', '-o', out)
        native(out,'vive_app_test',CASES)
        graph = invoke(consumer, cache, 'calls', '--entry', 'app.test')
        root, = graph['roots']
        policy, = graph['nodes'][root]['calls']
        reader, = graph['nodes'][policy]['calls']
        assert graph['nodes'][reader]['sourceName'] == 'packet.read'
        assert graph['nodes'][reader]['inputs'] == {'input': 'bytes', 'index': 'word'}
        assert len(graph['nodes']) == 3
    assert (p/'client.vive').read_bytes()==untouched
    for option in ([],['--body','*'],['--no-summaries']):
        artifact=tmp/'packets.vpkg'
        invoke(p, cache, 'pack', *option, '-o', artifact)
        (consumer/'vive.toml').write_text(app_manifest.replace('path="../lib"','artifact="../packets.vpkg"'))
        out=tmp/f'packed-{len(option)}.so'
        invoke(consumer, cache, 'build', '-o', out)
        native(out,'vive_app_test',CASES)
    base=writable.read_text()
    writable.write_text(base.replace('set answer 1','set answer 2'))
    invoke(p, cache, 'check', error='cannot establish ok word')
    writable.write_text(base)
    manifest.write_text(original)
    # A third outcome in the Surface implementation must not become Short.
    manifest.write_text(original.replace('"reader.vive", ','').replace('"policy.vive"]','"policy.vive","reader-surface.vive"]'))
    s=p/'reader-surface.vive'
    s.write_text('module packet; implements read(input,index) { return Found(index); }')
    invoke(p, cache, 'check')
    s.write_text('module packet; implements read(input,index) { return Found(index+1); }')
    invoke(p, cache, 'check', error='can trap')


if __name__ == "__main__":
    run(policies)
