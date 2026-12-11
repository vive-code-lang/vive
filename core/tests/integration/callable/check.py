"""Run a generic library with concrete and runtime-selected implementations."""
import ctypes as c
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / ".lake/build/bin"
SOURCE = HERE / "reduce.vive"
WORD = c.c_uint64


def export(work, source, entry, types):
    unit = work / f"{entry}.c"
    library = unit.with_suffix(".so")
    with unit.open("wb") as f:
        subprocess.run([BIN / "nativeC", "export", source, entry, "vive_probe"], stdout=f, check=True)
    subprocess.run([os.getenv("CC", "cc"), "-O2", "-shared", "-fPIC", "-I",
                    CORE / "runtime", unit, "-o", library], check=True)
    fn = c.CDLL(str(library)).vive_probe
    fn.argtypes, fn.restype = [*types, c.POINTER(WORD)], c.c_bool
    return fn


def compare(work, source, entry, cases):
    fn = export(work, source, entry, [WORD] * len(cases[0][0]))
    for args, expected in cases:
        ref = subprocess.check_output([BIN / "vive", "run", source, entry, *map(str, args)])
        assert json.loads(ref)["result"] == expected, (args, ref)
        out = WORD(91)
        assert fn(*args, c.byref(out)) == (expected is not None)
        assert out.value == (91 if expected is None else expected), (args, out.value)


def reject(work, source, reason):
    path = work / "bad.vive"
    path.write_text(source)
    proc = subprocess.run([BIN / "vive", "check", path], text=True, capture_output=True)
    assert proc.returncode == 1 and reason in proc.stderr, proc.stderr
    return proc.stderr


def closures(work):
    compare(work, HERE / "private.vive", "capture", [((12,), 42), ((0,), None)])
    compare(work, HERE / "private.vive", "ordinary", [((23,), 47)])
    fixture = HERE / "closure.vive"
    compare(work, fixture, "sum", [((1, 2), 45), ((2**64 - 1, 3), 37)])
    compare(work, fixture, "run_job", [((42,), 42)])
    compare(work, fixture, "borrowed", [((17,), 17)])
    source = fixture.read_text()
    reject(work, source.replace("return finish()?;", "finish()?; return finish()?;"),
           "not definitely live")
    reject(work, source.replace("count = count +% x;", "seed = seed +% x;"), "requires edit")
    reject(work, source.replace("ref.word(result,current);", "with move task {} ref.word(result,current);"),
           "live read span or reference")


def implementations(work):
    defaults = work / "defaults.vive"
    defaults.write_text("""module methods;
interface Reader { read self:&Self step:word=5 -> word; }
pub fn add(n:word) -> word {
    using c:Reader := fn => n +% step;
    return c.read()? +% c.read(3)?;
}
""")
    compare(work, defaults, "add", [((3,), 14)])
    promises = HERE / "promises.vive"
    for worker, promised in [("current", True), ("locked", True), ("helper", False)]:
        report = subprocess.check_output([BIN / "vive", "inspect", promises, worker, "0"])
        assert json.loads(report)["effects"]["deadlockFree"] is promised, worker
    reject(work, promises.read_text().replace("  invoke release(id) either\n", ""),
           "deadlock_free 'locked': worker returns while holding a lock")
    generic = HERE / "generic.vive"
    compare(work, generic, "exercise", [((0,), 0), ((42,), 42)])
    reject(work, generic.read_text().replace("Once.take_value(move callback)", "callback.take_value()"),
           "pass the receiver first with 'move'")
    reject(work, generic.read_text().replace("type Item = T;", "type Item = word;"),
           "slot 2 'value' has type ref<U>, expected ref<word>")
    reject(work, """
interface Read
  fn item(self:ref<Self>, other:ref<Self>) -> value:ref<word>@self
record Cell payload:word
fn wrong(left:ref<Cell>, right:ref<Cell>) -> borrowed:ref<word>@right = &right.payload
impl Read for Cell
  item = wrong
""", "'borrowed' has a loan from slot 2, expected a loan from slot 1")
    fixture = HERE / "implement.vive"
    compare(work, fixture, "read_twice", [((21,), 42)])
    compare(work, fixture, "settle", [((17,), 17)])
    mask = export(work, fixture, "mask", [c.POINTER(c.c_uint8), c.c_size_t, WORD])
    data = (c.c_uint8 * 256)(*range(256))
    count = WORD()
    assert mask(data, len(data), 73, c.byref(count)) and count.value == len(data)
    assert list(data) == [i ^ ((74 + i) % 256) for i in range(256)]

    source = fixture.read_text().replace("../../../std/", os.path.relpath(CORE / "std", work) + "/")
    reject(work, source.replace("fn => n;", "fn => move n;"),
           "requires a take receiver")
    reject(work, source.replace("fn => n;", "fn => { n = 1; return n; };"), "requires a writable receiver")


def main(work):
    closures(work)
    implementations(work)
    high = 2**64 - 1
    compare(work, SOURCE, "static_fold", [((17, 25), 42), ((high, 1), None)])
    compare(work, SOURCE, "dynamic_fold", [
        ((0, 17, 25), 42), ((1, 17, 25), 25), ((0, high, 1), None), ((1, high, 1), high),
    ])
    (work / "accumulate.vive").write_text((CORE / "std/accumulate.vive").read_text())
    generic = (HERE / "generic.vive").read_text().replace("Read.item(&c)", "Hidden.item(&c)")
    (work / "generic.vive").write_text(generic + """
interface Hidden { type Item; fn item(self:ref<Self>) -> borrowed:ref<Item>@self; }
impl<T> Hidden for Cell<T> { type Item = T; item = payload; }
""")
    client = work / "client.vive"
    # Only g.Read is both visible to the client and implemented for g.Cell.
    client.write_text((HERE / "client.vive").read_text() + """
interface Read { fn item(self:&Self) -> value:word; }
pub interface Hidden { fn item(self:&Self) -> value:word; }
""")
    compare(work, client, "generic", [((42,), 42)])
    for fixture, entry in ((SOURCE, "sum_bytes"), (client, "run")):
        fn = export(work, fixture, entry, [c.c_char_p, c.c_size_t])
        for data in [b"", bytes(range(256))]:
            result = WORD()
            assert fn(data, len(data), c.byref(result)) and result.value == sum(data)

    source = SOURCE.read_text().replace("../../../std/accumulate.vive", "accumulate.vive")
    receiver = source.replace("Accumulate.push(edit state,", "state.push(")
    reject(work, receiver, "calls Accumulate: push")
    reject(work, source.replace("  current = get_total", ""), "missing implementation")
    reject(work, source.replace("type Item = word", "type Item = bool", 1),
           "'Accumulate.push' (slot 2 'item' has type word, expected bool)")
    reject(work, source.replace("item:word)", "edit item:word)", 1), "stronger access")
    reject(work, source.replace("  ref.word(result,current)", "  drop(state)\n  ref.word(result,current)", 1),
           "live read span or reference")
    reject(work, source[:source.index("impl Accumulate for Largest")] + source[source.index("private dynamic"):],
           "no implementation")
    other = """
interface Current
  fn current(self:ref<Self>) -> value:ref<word>@self
impl Current for Total
  current = get_total
"""
    ambiguous = source.replace("Accumulate.current(&state)", "state.current()") + other
    choices = reject(work, ambiguous, "ambiguous method 'current'")
    assert "Accumulate.current" in choices and "Current.current" in choices, choices
    selected = work / "selected.vive"
    # Current has a different method, so Accumulate still supplies its second member.
    receiver = receiver.replace("Accumulate.current(&state)", "state.current()")
    selected.write_text("calls Accumulate: push\n" + receiver + other.replace("current", "value"))
    result = subprocess.check_output([BIN / "vive", "run", selected, "static_fold", "17", "25"])
    assert json.loads(result)["result"] == 42
    begin = source.index("impl Accumulate for Total")
    reject(work, source[:begin] + "bind Accumulate_push<Total,word> plus\n",
           "same receivers and associated types")
    print("Generic and lexical closures, static and dynamic reductions, borrowed results, refusal and implementation checks passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve())
