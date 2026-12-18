"""Run a generic library with concrete and runtime-selected implementations."""
import ctypes as c
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "reduce.vive"
WORD = c.c_uint64

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.scalar_cases import Probe, check_probes


def reject(work, source, reason):
    path = work / "bad.vive"
    path.write_text(source)
    proc = subprocess.run([BIN / "vive", "check", path], text=True, capture_output=True)
    assert proc.returncode == 1 and reason in proc.stderr, proc.stderr
    return proc.stderr


def closures(work):
    source = (HERE / "closure.vive").read_text()
    reject(work, source.replace("return finish()", "finish()\n  return finish()"),
           "not definitely live")
    reject(work, source.replace("count = count +% x", "seed = seed +% x"), "requires edit")
    reject(work, source.replace("ref.word(result,current)", "unpack task id\n  ref.word(result,current)"),
           "live read span or reference")

    # Each file defines the same lexical names. Two roots share one instance.
    for module, op in [("rise", "+%"), ("fall", "-%")]:
        (work / f"{module}.vive").write_text(f"""pub fn step<T:integer>(val x y:T):T
  task := fn => x {op} y
  return task()
""")
    client = work / "steps.vive"
    client.write_text("""import rise
import fall
pub fn wide(n:word):word
  x := rise.step(n,1)
  y := rise.step(u8(4),u8(2))
  return x +% word(y)
pub fn narrow(n:u8):u8
  x := rise.step(n,u8(1))
  return fall.step(x,u8(2))
""")
    rows = json.loads(subprocess.check_output([BIN / "vive", "coverage", client, "--entries"]))["exports"]
    proofs = {r["sourceName"]: r["proofs"]["sourceFramed"] for r in rows}
    for name in ("wide", "narrow"):
        assert proofs[name]["status"] == "proved", proofs[name]


def implementations(work):
    promises = HERE / "promises.vive"
    for worker, promised in [("current", True), ("locked", True), ("helper", False)]:
        report = subprocess.check_output([BIN / "vive", "inspect", promises, worker, "0"])
        assert json.loads(report)["effects"]["deadlockFree"] is promised, worker
    report = subprocess.check_output([BIN / "vive", "inspect", promises, "read_version", "0"])
    site, = json.loads(report)["sites"]
    assert site["call"]["implementation"] == {"procedure": "locked", "types": []}
    entry, = json.loads(subprocess.check_output([BIN / "vive", "coverage", promises, "locked"]))["exports"]
    for claim in ("sourceContract", "sourceFramed"):
        proof = entry["proofs"][claim]
        assert proof["status"] == "proved", proof
    reject(work, promises.read_text().replace("  invoke release(id) either\n", ""),
           "deadlock_free 'locked': worker returns while holding a lock")
    reject(work, promises.read_text() + """
record Outer
method version<O,A>(self:&A id:word out?:word) ok = out err =
bind version<Outer,_> Read.version
""", "'Read.version' is a method")
    generic = HERE / "generic.vive"
    reject(work, generic.read_text().replace("Once.take_value(move callback)", "callback.take_value()"),
           "pass the receiver first with 'move'")
    reject(work, generic.read_text().replace("Read<T> for Cell<T>", "Read<word> for Cell<T>"),
           "slot 2 'value' has type ref<U>, expected ref<word>")
    reject(work, """
interface Read
  fn item(self:&Self, other:&Self) -> value:&word@self
record Cell payload:word
fn wrong(left:&Cell, right:&Cell) -> borrowed:&word@right => &right.payload
impl Read for Cell
  item = wrong
""", "'borrowed' has a loan from slot 2, expected a loan from slot 1")
    fixture = HERE / "implement.vive"
    source = fixture.read_text()
    reject(work, source.replace("fn => n", "fn => move n"),
           "requires a take receiver")
    reject(work, source.replace("fn => n", "fn\n    n = 1\n    return n"), "requires a writable receiver")
    reject(work, source + """
fragment store_count()
  count := 1
  using reader:Reader<word> := fn
    count +%= 1
    return count
pub fn bad_reader()
  expand store_count()
""", "editing capture 'count' requires a writable receiver")
    reject(work, source.replace("return selected", "drop(lookup)\n  return selected"),
           "live read span or reference")


def imported_client(work):
    provider = work / "accum"
    provider.mkdir()
    (provider / "accumulate.vive").write_text((CORE / "std/accumulate.vive").read_text())
    generic = (HERE / "generic.vive").read_text().replace("view := Read.item(&c)", "view := Hidden.item(&c)")
    (provider / "generic.vive").write_text(generic + """
interface Hidden<Item>
  fn item(self:&Self) -> borrowed:&Item@self
impl<T> Hidden<T> for Cell<T>
  item = payload
""")
    client = work / "client.vive"
    # Only g.Read is both visible to the client and implemented for g.Cell.
    client.write_text((HERE / "client.vive").read_text() + """
interface Read
  fn item(self:&Self) -> value:word
pub interface Hidden
  fn item(self:&Self) -> value:word
""")
    return client


def compare(work, client):
    defaults = work / "defaults.vive"
    defaults.write_text("""interface Reader
  fn read(self:&Self, step:word=5):word
pub fn add(n:word):word
  using c:Reader := fn => n +% step
  return c.read() +% c.read(3)

type Count = word
interface Decode<Item>
  fn get(x:Self):Item
fn narrow(x:Count):u8 => u8(x)
impl Decode<u8> for Count
  get = narrow
pub fn decode(x:Count):word => word(Decode.get(x))
""")
    shadow = work / "shadow.vive"
    shadow.write_text("""methods Read.get
interface Read<V>
  fn get(self:&Self):V
record T n:u16 derive copy forget
record Row point:T derive copy forget
fn T_value(p:&T):u16 => p.n
fn point(r:&Row):T => r.point
impl Read<u16> for T
  get = T_value
impl Read<T> for Row
  get = point
fn next<T>(p:&T):word
  expected := word(Read.get<T,u16>(p) +% 1)
  guard expected == word(Read.get(p) +% u16(1))
  return expected
fn score<T:integer>(row:Row, n:T):word
  p := row.get()
  return word(p.value()) + next(&p) + word(p.get() +% 1) + word(n)
pub fn select_point(seed:word):word => score<word>(Row(T(65535)),seed)
pub fn increment(n:u16):word
  p := T(n)
  return word(Read.get(&p) +% 1)
""")
    reject(work, shadow.read_text().replace("u16(1)", "1"), "no implementation for 'Read_get<T,word>'")
    private = HERE / "private.vive"
    closure = HERE / "closure.vive"
    implement = HERE / "implement.vive"
    high = 2**64 - 1
    data = (c.c_uint8 * 256)(*range(256))
    sums = [(raw, sum(raw)) for raw in (b"", bytes(range(256)))]
    check_probes(SOURCE, [
        Probe("capture", [WORD], WORD, [(12, 42), (0, None)], private),
        Probe("ordinary", [WORD], WORD, [(23, 47)], private),
        Probe("sum", [WORD, WORD], WORD, [(1, 2, 45), (high, 3, 37)], closure),
        Probe("run_job", [WORD], WORD, [(42, 42)], closure),
        Probe("borrowed", [WORD], WORD, [(17, 17)], closure),
        Probe("suffix", [WORD], WORD, [(0, 44), (1, 43), (2, None)], closure),
        Probe("add", [WORD], WORD, [(3, 14)], defaults),
        Probe("decode", [WORD], WORD, [(255, 255), (256, None)], defaults),
        Probe("select_point", [WORD], WORD, [(7, 65542)], shadow),
        Probe("increment", [c.c_uint16], WORD, [(42, 43), (65535, 0)], shadow),
        Probe("via_choice", [WORD], WORD, [(41, 42)], HERE / "generic.vive"),
        Probe("exercise", [WORD], WORD, [(0, 0), (42, 42)], HERE / "generic.vive"),
        Probe("read_twice", [WORD], WORD, [(21, 42)], implement),
        Probe("choose", [WORD, WORD], WORD, [(41, 0, 41), (41, 1, 42), (41, 2, 100), (41, 3, None)], implement),
        Probe("settle", [WORD], WORD, [(17, 17)], implement),
        Probe("mask", [c.POINTER(c.c_uint8), c.c_size_t, WORD], WORD, [], implement,
              native_only=((data, len(data), 73, len(data)),)),
        Probe("static_fold", [WORD, WORD], WORD, [(17, 25, 42), (high, 1, None)]),
        Probe("dynamic_fold", [WORD] * 3, WORD, [
            (0, 17, 25, 42), (1, 17, 25, 25), (0, high, 1, None), (1, high, 1, high)]),
        Probe("generic", [WORD], WORD, [(42, 42)], client),
        Probe("sum_bytes", [c.c_void_p, c.c_size_t], WORD, sums),
        Probe("run", [c.c_void_p, c.c_size_t], WORD, sums, client),
    ])
    assert list(data) == [i ^ ((74 + i) % 256) for i in range(256)]


def receivers(work):
    source = SOURCE.read_text().replace("std.accumulate", "accum.accumulate")
    receiver = source.replace("Accumulate.push(edit state,", "state.push(")
    reject(work, receiver, "methods Accumulate.push")
    reject(work, source.replace("  current = get_total", ""), "missing implementation")
    reject(work, source.replace("Accumulate<word>", "Accumulate<bool>", 1),
           "'Accumulate.push' (slot 2 'item' has type word, expected bool)")
    reject(work, source.replace("item:word)", "edit item:word)", 1), "stronger access")
    reject(work, source.replace("  ref.word(result,current)", "  drop(state)\n  ref.word(result,current)", 1),
           "live read span or reference")
    reject(work, source.replace("Max value:Largest", "Max value:Largest tag:word"),
           "one payload per case")
    reject(work, source[:source.index("impl Accumulate<word> for Largest")] + source[source.index("variant Operation"):],
           "no implementation")
    other = """
interface Current
  fn current(self:&Self) -> value:&word@self
impl Current for Total
  current = get_total
"""
    receiver = receiver.replace("Accumulate.current(&state)", "state.current()")
    reject(work, "methods Accumulate.push\n" + receiver + other, "no method 'current' selected")
    selected = work / "selected.vive"
    selected.write_text("methods Accumulate.push, Accumulate.current\n" + receiver + other)
    result = subprocess.check_output([BIN / "vive", "run", selected, "static_fold", "17", "25"])
    assert json.loads(result)["result"] == 42
    begin = source.index("impl Accumulate<word> for Total")
    reject(work, source[:begin] + "bind Accumulate_push<Total,word> plus\n",
           "same receivers and associated types")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        client = imported_client(work)
        closures(work)
        implementations(work)
        receivers(work)
        compare(work, client)
