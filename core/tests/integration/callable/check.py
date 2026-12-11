"""Run a generic library with concrete and runtime-selected implementations."""
import ctypes as c
import json
import os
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
    reject(work, source.replace("return finish()?;", "finish()?; return finish()?;"),
           "not definitely live")
    reject(work, source.replace("count = count +% x;", "seed = seed +% x;"), "requires edit")
    reject(work, source.replace("ref.word(result,current);", "with move task {} ref.word(result,current);"),
           "live read span or reference")


def implementations(work):
    promises = HERE / "promises.vive"
    for worker, promised in [("current", True), ("locked", True), ("helper", False)]:
        report = subprocess.check_output([BIN / "vive", "inspect", promises, worker, "0"])
        assert json.loads(report)["effects"]["deadlockFree"] is promised, worker
    reject(work, promises.read_text().replace("  invoke release(id) either\n", ""),
           "deadlock_free 'locked': worker returns while holding a lock")
    generic = HERE / "generic.vive"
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
    source = fixture.read_text().replace("../../../std/", os.path.relpath(CORE / "std", work) + "/")
    reject(work, source.replace("fn => n;", "fn => move n;"),
           "requires a take receiver")
    reject(work, source.replace("fn => n;", "fn => { n = 1; return n; };"), "requires a writable receiver")


def imported_client(work):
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
    return client


def compare(work, client):
    defaults = work / "defaults.vive"
    defaults.write_text("""module methods;
interface Reader { read self:&Self step:word=5 -> word; }
pub fn add(n:word) -> word {
    using c:Reader := fn => n +% step;
    return c.read()? +% c.read(3)?;
}
""")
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
        Probe("add", [WORD], WORD, [(3, 14)], defaults),
        Probe("exercise", [WORD], WORD, [(0, 0), (42, 42)], HERE / "generic.vive"),
        Probe("read_twice", [WORD], WORD, [(21, 42)], implement),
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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        client = imported_client(work)
        closures(work)
        implementations(work)
        receivers(work)
        compare(work, client)
