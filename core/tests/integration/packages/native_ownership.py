"""Observe transferred, returned and refused values through linked package calls."""
import ctypes
import json
import shutil
import subprocess
import sys

from check import HERE, ROOT, invoke, run


def ownership(work):
    owner, client = work/"owner", work/"caller"
    owner.mkdir()
    client.mkdir()
    (owner/"vive.toml").write_text('[package]\nlanguage="1"\nname="owners"\nversion="1"\n')
    (client/"vive.toml").write_text('[package]\nlanguage="1"\nname="caller"\nversion="1"\n[dependencies]\nowners={path="../owner"}\n')
    consume = owner/"lib.vive"
    consume.write_text("pub proc consume in token:owner x:word ok x err token x\n  drop token\n  return ok\nend\n")
    (client/"lib.vive").write_text("import owners (consume)\npub proc finish in token:owner x:word ok x err x\n  call consume token x ?\n  return ok\nend\n")
    cache = work/"ownership-cache"
    invoke(client,cache,"check")
    consume.write_text(consume.read_text().replace("  drop token", "  eq x 0 else refuse\n  drop token")
                       .replace("end\n","refuse: return err\nend\n"))
    failure = invoke(client, cache, "check", error="finish")
    assert "token" in failure, failure


def partial_write(work):
    provider, client = work/"getter", work/"observer"
    provider.mkdir()
    client.mkdir()
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="getter"\nversion="1"\n')
    (provider/"lib.vive").write_text("""pub proc read in data:bytes count:word out?:word ok = out err =
  locals value:word
  bytes.load value data 0 ?
  add count count 1
  eq count 1 ?
  add out value count
  return ok
end
pub proc remember in slot:owner x:word ok = err =
  owner.store slot 0 x ?
  return ok
end
proc field in data:mutbytes value:word ok = err =
  bytes.write data 1 u16be value ?
  return ok
end
pub proc header in value:word data:mutbytes ok = err =
  call field data value ?
  return ok
end
pub proc mark in row:mutbytes mode:word ok = err =
  bytes.store row 0 42 else failed
  eq mode 0 -> done failed
done: return ok
failed: fault
end
""")
    manifest = ('''[package]
language="1"
name="observer"
version="1"
[exports]
observe="vive_observe"
copy="vive_copy_header"
stamp="vive_stamp"
[dependencies]
getter={SOURCE}
''')
    (client/"lib.vive").write_text("""import getter (read, remember, header, mark)
pub proc observe in data:bytes out?:word ok = out err =
  locals first:word second:word count:word
  set count 0
  call read data count first ?
  call read data count second -> unexpected refused
unexpected: set out second
  return ok
refused: add out first count
  return ok
end
pub proc copy in src:bytes dst:mutbytes x:word ok = err =
  locals slot:owner prefix:word value:word
  owner.new slot 1 ?
  call remember slot x else discard
  owner.load value slot 0 else discard
  drop slot
  bytes.load prefix src 0 ?
  bytes.store dst 0 prefix ?
  call header value dst ?
  return ok
discard: drop slot
  return err
end
pub proc stamp in row:mutbytes off:word mode:word ok = err =
  call mark row[off,1] mode -> done missed
done: bytes.store row 0 91 ?
  return ok
missed: return ok
end
""")
    cache = work/"getter-cache"
    invoke(provider, cache, "pack", "-o", work/"getter.vpkg")
    for mode, dependency in (("source", 'path="../getter"'), ("archive", 'artifact="../getter.vpkg"')):
        (client/"vive.toml").write_text(manifest.replace("SOURCE", dependency))
        library = work/(mode+"-getter.so")
        emitted = work/(mode+"-getter")
        invoke(client, cache, "build", "-o", library, "--emit-dir", emitted)
        image = ctypes.CDLL(str(library))
        fn = image.vive_observe
        word = ctypes.c_uint64
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(word)]
        fn.restype = ctypes.c_bool
        value = word(73)
        assert not fn(b"", 0, ctypes.byref(value)) and value.value == 73
        assert fn(b"A", 1, ctypes.byref(value)) and value.value == ord("A")+1+2
        copy = image.vive_copy_header
        copy.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t, word]
        copy.restype = ctypes.c_bool
        for n, v, result in [(3, 0x4243, b"ABC"), (2, 0x4243, b"A.."), (3, 65536, b"A..")]:
            data = ctypes.create_string_buffer(b"...")
            assert copy(b"A", 1, data, n, v) == (result == b"ABC")
            assert data.value == result
        sites = json.loads((emitted/"bounds.json").read_bytes())
        call = (client/"lib.vive").read_text().splitlines().index("  call header value dst ?") + 1
        assert any(row["location"] == f"observer@1/lib.vive:{call}" and row["width"] == 2 for row in sites)
        # A failed window skips the worker. A fault keeps its write and skips both caller exits.
        stamp = image.vive_stamp
        stamp.argtypes = [ctypes.c_void_p, ctypes.c_size_t, word, word]
        stamp.restype = ctypes.c_bool
        for offset, fail, ok, expected in [(1, 0, True, [91, 42]), (2, 0, True, [7, 8]), (1, 1, False, [7, 42])]:
            row = (ctypes.c_uint8 * 2)(7, 8)
            assert stamp(row, 2, offset, fail) == ok and list(row) == expected


def logical_results(work):
    provider, app, cache = work/"update", work/"counter", work/"counter-cache"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="update"\nversion="1"\n')
    step = provider/"lib.vive"
    step.write_text("""places: word
pub proc step(right?, edit count, left?) -> left right ! left
  count +%= 1
  left = count
  guard count < 10
  right = 7
""")
    (app/"lib.vive").write_text("""places: word
pub import update (step)
pub fn observe(n) -> first second count
  count = n
  first, second = 3, 5
  on fail return
  first, second = step(edit count)
""")
    manifest = '[package]\nlanguage="1"\nname="counter"\nversion="1"\n[exports]\nobserve="vive_observe"\n[dependencies]\n'
    invoke(provider, cache, "pack", "-o", work/"update.vpkg")
    for mode, dependency in (("source", 'path="../update"'), ("archive", 'artifact="../update.vpkg"')):
        config = manifest + 'update={' + dependency + '}\n'
        (app/"vive.toml").write_text(config.replace('observe="vive_observe"', 'step="vive_step"'))
        library = work / (mode + "-step.so")
        invoke(app, cache, "build", "-o", library)
        advance = ctypes.CDLL(str(library)).vive_step
        word = ctypes.c_uint64
        advance.argtypes, advance.restype = [ctypes.POINTER(word)] * 3, ctypes.c_bool
        count, left, right = word(8), word(), word()
        assert advance(count, left, right) and (count.value, left.value, right.value) == (9, 9, 7)
        assert not advance(count, left, right) and (count.value, left.value, right.value) == (10, 9, 7)
        (app/"vive.toml").write_text(config)
        out = work/(mode+"-counter.so")
        invoke(app, cache, "build", "-o", out)
        fn = ctypes.CDLL(str(out)).vive_observe
        fn.restype = ctypes.c_bool
        for n, expected in [(1, (2, 7, 2)), (9, (10, 5, 10))]:
            fields = [word() for _ in expected]
            assert fn(word(n), *(ctypes.byref(v) for v in fields))
            assert tuple(v.value for v in fields) == expected
        if mode == "source":
            # Returning a consumed count on both exits has the same physical
            # frame as editing it. The caller now requires a move and three bindings.
            step.write_text(step.read_text().replace('edit count', 'take count').replace(
                '-> left right ! left', '-> count left right ! count left'))
            invoke(app, cache, "check", error="move count")
            shutil.rmtree(provider)


def split_frames(work):
    cuts, user = work/"cuts", work/"lend"
    cuts.mkdir()
    user.mkdir()
    (cuts/"vive.toml").write_text('[package]\nlanguage="1"\nname="cuts"\nversion="1"\n')
    (cuts/"lib.vive").write_text("pub proc visit in left:mutslice<word> right:mutslice<word> out?:word ok = out err =\n  slice.len out right\n  return ok\nend\n")
    (user/"vive.toml").write_text('[package]\nlanguage="1"\nname="lend"\nversion="1"\n[dependencies]\ncuts={artifact="../cuts.vpkg"}\n')
    (user/"lib.vive").write_text("""import cuts (visit)
pub proc split_reader in data:buffer<word> cut:word out?:word ok = out err =
  split.call visit data cut out ?
  return ok
end
pub proc range_reader in part:mutslice<word> out?:word ok = out err =
  ranges.call visit part 0 1 2 3 out ?
  return ok
end
""")
    cache = work/"cuts-cache"
    invoke(cuts,cache,"pack","-o",work/"cuts.vpkg")
    shutil.rmtree(cuts)
    result = invoke(user,cache,"check")
    public = invoke(user,cache,"interface")["modules"]["lend@1/"]["core"]
    assert public["split_reader"] in result["checked"]


def empty_cursor(work):
    project = work / "cursor"
    project.mkdir()
    (project / "vive.toml").write_text('[package]\nlanguage="1"\nname="empty"\nversion="1"\n[bin]\ncursor="main"\n')
    (project / "lib.vive").write_text("""pub fn main():word
  cells := buffer.init<word>(0)
  if try compact.open(cur,cells,1)
    drop cur
    return 2
  start := 0
  if !try compact.open(cur,cells,start)
    drop cells
    return 1
  drop cur
  return 0
""")
    exe = work / "empty"
    invoke(project, work / "cursor-cache", "build", "--bin", "cursor", "-o", exe)
    subprocess.run([exe], check=True)


def resident_queue(work):
    src = shutil.copytree(HERE/"queue", work/"queue-source")
    source = src/"lib.vive"
    original = source.read_text()
    source.write_text(original.replace("put ..Update", "put self:&Self, ..Update", 1))
    invoke(src, work/"queue-cache", "emit", "-o", work/"headers", error="duplicate parameter or output")
    # A signature edit joins and leaves the group while the other workers stay cached.
    for shared in (False, True, False):
        source.write_text(original.replace("slots<Other>", "slots<Queue>") if shared else original)
        kind, library = ("shared", "queue.so") if shared else ("static", "queue.a")
        # The host in client.cc supplies the ticket finalizer when the shared library loads.
        host = ["--ldflag=-Wl,-U,_release_ticket"] if shared and sys.platform == "darwin" else []
        invoke(src, work/"queue-cache", "build", "--header", work/"queue.h", "--kind", kind, *host, "-o", work/library)
        invoke(src, work/"queue-cache", "emit", "-o", work/"headers")
        includes = ["-I", work, "-I", work/"headers", "-I", ROOT/"core/runtime"]
        subprocess.run(["cc", "-std=c11", *includes, "-c", src/"frames.c", "-o", work/"frames.o"], check=True)
        subprocess.run(["c++", "-std=c++20", *includes,
                        src/"client.cc", src/"length.cc", work/"frames.o", work/library, f"-Wl,-rpath,{work}",
                        "-o", work/"queue"], check=True)
        subprocess.run([work/"queue", *(["shared"] if shared else [])], check=True)

    # Even inline projections must be legal C and need no link when unused.
    for cc, language, standard in [("cc", "c", "c11"), ("c++", "c++", "c++17")]:
        subprocess.run([cc, "-std=" + standard, "-O0", "-I", ROOT/"core/runtime",
                        "-include", work/"queue.h", "-x", language, "-", "-o", work/"unused"],
                       input=b"int main(void) { return 0; }", check=True)
    image = src/"image.vive"
    original = image.read_text()
    image.write_text(original.replace("print_number(job:&Print)", "print_number(job:Print)"))
    invoke(src, work/"queue-cache", "emit", "-o", work/"headers", error="needs a reference")
    image.write_text(original)
    jobs = src/"jobs.vive"
    jobs.write_text(jobs.read_text().replace(", (Sweep, last)", ""))
    invoke(src, work/"queue-cache", "check", error="missing Payload arm 'Sweep'")


def saved_move(work):
    src = work/"saved-move"
    src.mkdir()
    (src/"vive.toml").write_text('[package]\nlanguage="1"\nname="banks"\nversion="1"\n[bin]\nsaved="main"\n')
    (src/"lib.vive").write_text("""proc relay in src:f64 dst?:f64 ok dst err =
  move src dst
  return ok
end

pub proc main in - ok - err -
  locals src:f64 dst:f64 value:word
  fp.of_word src 12
  save src 42
  call relay src dst ?
  restore value dst ?
  eq value 42 ?
  return ok
end
""")
    exe = work/"saved"
    invoke(src, work/"banks-cache", "build", "--bin", "saved", "-o", exe)
    subprocess.run([exe], check=True)

    # Swapping private values alone cannot observe a caller's saved stack.
    (src/"vive.toml").write_text('[package]\nlanguage="1"\nname="banks"\nversion="1"\n[exports]\nrotate="vive_rotate"\n')
    (src/"lib.vive").write_text("""fn swap(a b:f32) -> x y:f32
  x = b
  y = a

pub fn rotate(a b:f32) -> result:f32
  let x y:f32
  x, y = swap(a, b)
  x, y = swap(x, y)
  result = x
""")
    report = invoke(src, work/"banks-cache", "emit", "-o", work/"rotated")
    assert not report["runtime"], report
    library = work/"rotated.so"
    invoke(src, work/"banks-cache", "build", "-o", library)
    rotate = ctypes.CDLL(str(library)).vive_rotate
    bits = ctypes.c_uint32
    rotate.argtypes = [bits, bits, ctypes.POINTER(bits)]
    rotate.restype = ctypes.c_bool
    result = bits()
    assert rotate(0x7f800001, 0x80000000, ctypes.byref(result))
    assert result.value == 0x7f800001

    # A local owner starts with empty banks. Editing the caller to save a word
    # changes its shared callee's move. The state entry also calls `answer`,
    # which carries no banks and must not connect the two entries.
    class Item(ctypes.Structure):
        _fields_ = [("value", ctypes.c_uint64)]

    with (src/"vive.toml").open("a") as manifest:
        manifest.write('remember="vive_remember"\nrelay="vive_relay"\n')
    product = """places: word
pub record Item repr C value:word derive copy forget
fn answer -> value
  value = 42
pub proc remember in state:slots<word> ok = err =
  locals value:word
  call answer value ?
  slots.reserve state 1 ?
  slots.put state 0 value ?
  return ok
end
pub fn relay(take src:Item) -> dst:Item
  move src dst
pub fn rotate(take src:Item) -> dst:Item
  let marker:word, local:owner
  invoke answer marker ?
  if try owner.new(local, marker)
    marker = local.len
    drop local
"""
    call = "  invoke relay src dst ?\n"
    saved = "  save src marker\n" + call + """  let got:word
  restore got dst else undo
  eq got 42 else undo
  return
  undo:
  drop(dst)
  fail
"""
    for name, body in [("plain", call), ("saved", saved), ("restored", call)]:
        (src/"lib.vive").write_text(product + body)
        report = invoke(src, work/"banks-cache", "emit", "-o", work/f"{name}-product")
        assert bool(report["runtime"]) == (name == "saved"), report
        library = work/f"{name}.so"
        invoke(src, work/"banks-cache", "build", "-o", library)
        move = ctypes.CDLL(str(library)).vive_rotate
        move.argtypes = [Item, ctypes.POINTER(Item)]
        move.restype = ctypes.c_bool
        result = Item()
        assert move(Item(13), ctypes.byref(result)) and result.value == 13


if __name__ == "__main__":
    run(ownership, partial_write, logical_results, split_frames, saved_move, empty_cursor, resident_queue)
