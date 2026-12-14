"""Switch implementations behind unchanged callers, then pack and replay the library."""
import ctypes
import shutil

from check import HERE, invoke, run
from scoped_imports import package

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
    core=original + '\n[providers]\n"policy.vive" = "policy-core.vive"\n'
    consumer=tmp/'consumer'
    consumer.mkdir()
    app_manifest='''[package]
language="1"
name="application"
version="1"
[[module]]
name="app"
sources=["main.vive"]
[dependencies]
packets={path="../lib"}
[exports]
"app.test"="vive_app_test"
'''
    (consumer/'main.vive').write_text('import packets.packet as wire\n'
        'pub fn test(input:bytes, i:word):bool => wire.valid(input, index:i)?\n')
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
    writable.write_text(base.replace('bool-set answer true','set answer 2'))
    invoke(p, cache, 'check', error='expected word, found bool')
    writable.write_text(base)
    manifest.write_text(original)
    # Private declarations can be implemented in another file. They never
    # become visible to a package that imports the assembled module.
    caller = consumer/'main.vive'
    caller.write_text(caller.read_text().replace('as wire', 'as wire (read)'))
    invoke(consumer, cache, 'check', error='read')
    # Removing a body leaves the shared declaration unimplemented.
    manifest.write_text(original.replace('"reader.vive", ', ''))
    invoke(p, cache, 'check', error='missing implementation')
    manifest.write_text(original.replace('"policy.vive"', '"policy.vive", "policy-core.vive"'))
    invoke(p, cache, 'check', error="no unimplemented declaration for 'valid'")
    manifest.write_text(original)
    api, body = p/'interface.vive', p/'policy.vive'
    api.write_text(api.read_text() + 'pub record Row n:word\npub fn lend(input(n):&Row) -> item:&word@input\n')
    body.write_text(body.read_text() + 'implements lend(`true`)\n  return &n\n')
    selected = p/'selected.vive'
    api.rename(selected)
    api.write_text('pub fn unused():word\n')
    manifest.write_text(original + '\n[providers]\n"interface.vive" = "selected.vive"\n')
    signature, = invoke(p, cache, 'signature', '--entry', 'packet.lend')['signatures']
    assert signature['success'][0]['type'] == '&word@input'
    selected.write_text(selected.read_text().replace('@input', '@`true`'))
    invoke(p, cache, 'check', error="unknown borrow source 'true'")


def two_versions(tmp):
    for version in ["1", "2"]:
        library = tmp / version
        library.mkdir()
        (library / "vive.toml").write_text(f'[package]\nlanguage="1"\nname="codec"\nversion="{version}"\n')
        (library / "lib.vive").write_text(f"pub fn pick(x:word, bias:word={version}):word => x + bias\n")
    app = tmp / "difference"
    app.mkdir()
    (app / "vive.toml").write_text(
        '[package]\nlanguage="1"\nname="app"\nversion="1"\n[dependencies]\n'
        'old = {package="codec", version="1", path="../1"}\n'
        'new = {package="codec", version="2", path="../2"}\n')
    (app / "lib.vive").write_text(
        "import old (pick as left)\npub import new (pick as right)\n"
        "pub fn delta(x:word):word => right(x)? - left(x)?\n")
    cache = tmp / "cache"
    artifact = tmp / "app.vpkg"
    invoke(app, cache, "pack", "--body", "*", "-o", artifact)
    for p in [app, artifact]:
        assert invoke(p, cache, "run", "--entry", "delta", "--inputs", "8")["result"] == 1
        sig, = invoke(p, cache, "signature", "--entry", "right")["signatures"]
        assert sig["declaration"]["file"] == "codec@2/lib.vive"
        assert sig["parameters"][1]["default"] == "2"
    # Both names stay usable when an upgrade makes the two edges converge.
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace('version="1", path="../1"', 'version="2", path="../2"'))
    assert invoke(app, cache, "run", "--entry", "delta", "--inputs", "8")["result"] == 0


def reexported_type(tmp):
    package(tmp, "types", """pub signature Read(x:word)
pub record Box value:word derive copy forget
pub fn Box_read(row:Box):word => row.value
fn Box_secret(row:Box):word => 72
""")
    bridge = package(tmp, "bridge", "pub import types (Box as Item, Read as Params)\n", "types")
    source = """import bridge (Item as Cell, Params)
fn Cell_read(row:Cell):word => 17
pub fn receive(..Params):word
  row:Cell := Cell(x)
  return row.read()?
"""
    app = package(tmp, "receiver", source, "bridge")
    cache = tmp / "cache"
    assert invoke(app, cache, "run", "--entry", "receive", "--inputs", "7")["result"] == 7
    invoke(bridge, cache, "pack", "-o", tmp / "bridge.vpkg")
    config = app / "vive.toml"
    config.write_text(config.read_text().replace('"../bridge"', '{artifact="../bridge.vpkg"}')
                      + '[exports]\nreceive="vive_receive"\n')
    library = tmp / "receive.so"
    invoke(app, cache, "build", "-o", library)
    receive = ctypes.CDLL(str(library)).vive_receive
    result = ctypes.c_uint64()
    assert receive(ctypes.c_uint64(7), ctypes.byref(result)) and result.value == 7
    (app / "lib.vive").write_text(source.replace("row.read()", "row.secret()"))
    invoke(app, cache, "check", error="no method 'secret'")


def retained_storage(tmp):
    rows = package(tmp, 'rows', """pub record Row value:word derive copy forget
pub fn read(row:Row):word => row.value
pub fn bump(edit row:Row)
  row.value += 1
""")
    source = """import rows as p
proc relay in row:p.Row ok = err =
  call p.bump row ?
  return ok
end
pub fn inspect(row:p.Row):word
  return p.read(row)?
"""
    app = package(tmp, 'inspect', source, 'rows')
    cache, body = tmp/'rows-cache', app/'lib.vive'
    invoke(rows, cache, 'pack', '--no-summaries', '-o', tmp/'rows.vpkg')
    config = app/'vive.toml'
    for dep in ('"../rows"', '{artifact="../rows.vpkg"}'):
        config.write_text(config.read_text().replace('"../rows"', dep))
        body.write_text(source)
        invoke(app, cache, 'check')
        body.write_text(source.replace('  return p.read', '  invoke relay row ?\n  return p.read'))
        invoke(app, cache, 'check', error="input 'row' requires edit")
    body.write_text(source.replace('  return p.read', '  row.value = 3\n  return p.read'))
    invoke(app, cache, 'check', error="'row' is read-only")
    body.write_text("""pub fn change(data:word[2])
  let v:mutview<word>
  view.open v data 0 2 ?
  using v
  v[0] = 7
""")
    invoke(app, cache, 'check', error="input 'data' requires edit")


if __name__ == "__main__":
    run(policies, two_versions, reexported_type, retained_storage)
