# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Small, self-contained lessons for the compiler that shipped them."""
import argparse
import json
from typing import NamedTuple


class Lesson(NamedTuple):
    text: str
    source: str
    entry: str
    cases: tuple[tuple[str, dict], ...]
    queries: tuple[str, ...] = ()


_OVERVIEW = Lesson(
    """Start with one .vive file. No project or network needed. Use ./vive in a
checkout. Match vive --version to the compiler used by your project.

Declare pub fn in column one. Indent blocks; omit braces and semicolons.
word is unsigned 64-bit. Bind with := and update with =. A false guard,
checked overflow or a bad index refuses. Ordinary calls propagate refusal.
Read status even on exit 0: ok has result; err may carry error. Check edits
on both exits. A fault is not a refusal.

With r:&word, held := r keeps the loan; saved:word := r copies the value.
End loans before changing their backing. Pass edit x to edit, move x to take.
For std.map, get lends and copy reads a copy. Both refuse on a miss.

Use signature for call forms and exits, not to check the body. For a checked
function, context shows the body and direct contracts. Add --expand NAME for
a helper; --format auto may return source instead. Its revision tracks source,
not the compiler. Context needs Git. For a package with vive.toml, use
vive check DIR and vive test DIR. See vive --help for other commands.""",
    """pub fn price(n:word):word
  guard n > 0
  return n * 3
""",
    "price",
    (("5", {"status": "ok", "result": 15}), ("0", {"status": "err", "result": None})),
    ("vive signature demo.vive --entry price", "vive context demo.vive --entry price --format auto"),
)

_TOPICS = {
    "syntax": Lesson(
        """Declare a typed fn; pub exposes it to clients. Use => for one expression,
otherwise indent statements under the header. No colon after if or while.
Use # for comments. A hyphen subtracts; quote a name like `item-id`.

x := expr binds a local. x:T := expr fixes its type. x = expr writes an
existing place. Declare a local before a branch to assign it on both paths.
word is unsigned 64-bit, u8 is 0..255, bool takes true or false. Widen before
arithmetic: word(x) + 1. Use +% only to wrap. Narrowing can refuse.

bytes borrows a byte range. Index from zero; src[a..b] excludes b. Test the
bounds before reading or let a bad read refuse. Pass bytes as hex: pairs,
a span of words as span:1,2,3. Give live inputs in declaration order.""",
        """pub fn count_byte(src:bytes, key:u8):word
  i := 0
  hits := 0
  while i < src.len
    if src[i] == key
      hits += 1
    i += 1
  return hits
""",
        "count_byte",
        (("hex:410041 65", {"status": "ok", "result": 2}), ("hex: 0", {"status": "ok", "result": 0})),
    ),
    "ownership": Lesson(
        """Choose a copy, a loan or a transfer. A place holds a live value or is vacant.
Read a scalar with x; val x:word gives the callee a writable private copy.
&x lends the place. Inferred locals keep a loan: held := loan does not copy
the referent. saved:word := held takes a snapshot. To copy a copyable record
through a loan into a vacant place, use dup dst loan.

For a slice xs:T[], for x in xs copies each copyable item; for x in &xs
borrows it. A returned bytes@src borrows from src, never from a dead local.
Keep the lender live; finish loans before conflicting writes, moves or growth.

edit x permits changes that can survive refusal. move x supplies take x:T;
track where that owner goes on success and refusal. List a returned take
on each exit that gives it back. Use using for a disposable block local,
not to abandon a mandatory duty. Settle or transfer duties on every path.""",
        """pub fn replace(x y:word) -> old now:word
  current := x
  loan := &current
  held := loan
  saved:word := held
  current = y
  return saved, current
""",
        "replace",
        (("7 9", {"status": "ok", "result": [7, 9]}),),
    ),
    "errors": Lesson(
        """A function has two ordinary exits. -> names success results, ! refusal
results. return supplies the first, fail the second. A false guard or a
refused expression reaches the active handler or propagates. A direct fail
skips refusal handlers. Fill the promised outputs on each path.

Use match try f(x) with ok(value) and err(code) arms to handle one call.
Use bare ok or err for an empty exit. Failure preparing an argument occurs
before entry. A returned variant tagged Err can itself be a success.

For typed run, both ok and err exit 0. Inspect result, error, edits and
mutableBytes, not just the exit code. A fault bypasses refusal handlers
(status trap, exit 1). Bad input or a compiler diagnostic is not a returned
frame. Use signature for modes and exit order, then test both outcomes.
Here the attempt counter wraps deliberately and changes even on refusal.""",
        """pub fn charge(edit attempts:word, balance amount:word) -> paid:word ! deficit:word
  attempts = attempts +% 1
  if amount > balance fail amount -% balance
  return amount
""",
        "charge",
        (("3 9 6", {"status": "ok", "result": 6, "edits": {"attempts": 4}}),
         ("3 4 6", {"status": "err", "result": None, "error": 2, "edits": {"attempts": 4}})),
        ("vive signature demo.vive --entry charge",),
    ),
    "concurrency": Lesson(
        """Declare !{spawn} on public callers, including indirect callers. With match
parallel, prepare arguments left to right. Handle all four pairs of ordinary
exits and unstarted. The workers join before a result arm runs. A launch
refusal returns named offers; argument preparation can already have edited
state. Retry serially here because the workers only read scalar inputs.

Keep lenders live through the join. Use disjoint storage for writes, e.g.
edit dst[..cut] and edit dst[cut..]. A bad cut can refuse before launch.
One worker refusing does not undo sibling writes. Cancellation is not rollback.

For a scope with h := spawn work(x), consume the observation with await h
once on each path inside the scope. Check provider thread safety separately.
A successful Reference run does not establish native scheduling or speed.""",
        """fn square(n:word):word => n * n

pub fn sum_squares(a b:word):word !{spawn}
  match parallel square(a) | square(b)
    ok(x), ok(y) => return x + y
    ok(_), err => fail
    err, ok(_) => fail
    err, err => fail
    unstarted => return square(a) + square(b)
""",
        "sum_squares",
        (("3 4", {"status": "ok", "result": 25}), ("4294967296 0", {"status": "err", "result": None})),
    ),
    "std": Lesson(
        """Use dotted names for the bundled SDK. See the import in demo.vive below.
In a package also list direct imports in vive.toml:
[dependencies]
std = { modules = ["map"] }

Ask signature for modes, type arguments and both exits. Query the importing
file to use its aliases. The example reads the old price, ends the loan,
replaces the price, then reads a copy. Missing keys refuse, not zero.

std.map as table: table.Map<K,V> owns keys and values.
  table.init<K,V>(reserve)          Create a map.
  table.len(&m)                      Count entries.
  table.contains(&m, &k)             Test membership (bool).
  table.get(&m, &k)                  Lend &V from m.
  table.copy(&m, &k)                 Copy V if permitted.
  table.remove(edit m, &k)           Take V; remove_entry also returns K.
  table.put(edit m, move k, move v)  Insert or replace, keeping a resident key.
With the same write arguments, try_insert refuses duplicates. On a duplicate,
insert_if_absent drops the offers and returns 0; insertion returns 1.
On refusal these three writes return both offers. End loans before editing.

Keep names with their module. std.map exports Map, get, copy and put.
std.owned_hash_map uses HashMap, map_get, map_copy and map_put instead.
For binary keys import std.packed_bytes (PackedBytes) and use
table.Map<PackedBytes,V>. Pass a bytes view directly to put_bytes,
get_bytes, copy_bytes or remove_bytes. Embedded zeroes count. put_bytes
returns the offered value on refusal. put_text validates UTF-8 first.

Other starting points (import each module with the indicated alias):
  std.vector as v: v.Vector<T>, v.init<T>(cap), v.push(edit xs, move x),
    v.pop(edit xs). xs.len counts live elements. v.reserve(edit xs, extra)
    reserves additional space and can relocate storage. Borrow &xs[i] or
    copy xs[i] when permitted. Empty pop refuses.
  std.deque as q: q.Deque<T>, q.push_back(edit d, move x), q.pop_front(edit d).
  std.set as s: s.Set<T>, s.contains(&items, &x), s.try_insert(edit items, move x).
  std.search: lower_bound on a sorted span finds the first element >= key.
    It returns that index (2 below), or the span length if there is none.

Use using for locally owned disposable collections. A library name does not
promise that every type supports copying, dropping, hashing or native export.""",
        """import std.map as table

pub fn quote(key:word) -> before after:word
  using prices:table.Map<word,word> := table.init(0)
  table.put(edit prices, 7, 19)
  loan := table.get(&prices, &key)
  saved:word := loan
  table.put(edit prices, 7, 23)
  return saved, table.copy(&prices, &key)
""",
        "quote",
        (("7", {"status": "ok", "result": [19, 23]}), ("8", {"status": "err", "result": None})),
        ("vive signature demo.vive --entry 'table.get<word,word>'",
         "vive signature std.search --entry lower_bound", "vive run std.search lower_bound span:1,3,6 4"),
    ),
    "migration": Lesson(
        """Work on a copy. Keep both SDKs, dependencies and observations. From draft
522 to 523 use vive migrate --help. Preview with the trusted old SDK. Review
bindings, widths, edits and cleanup before --proposal FILE --apply. Re-test
both exits. Quote a name in text `view` needle; write text, view needle
for a mode. Pin a worker if a discarded match result would choose its type.

Remove a trailing ? on an ordinary expression call: refusal propagates.
Keep ? on explicit instruction edges and vacant frame slots. Quote each
hyphenated name with backticks. Use bool predicates directly; convert with
word(flag) before a calculation or generic call that must stay word-sized.

Check packed offsets. src.u16le[i] indexes cells, src.u16le[@i] starts at
byte i. A bad extent refuses. The same index below selects different bytes.

For language 1, put language = "1" under [package] in vive.toml. Rebuild
old archives and their clients from source together. Review dependency and
ABI changes before renewing locks or approvals. Run vive test DIR.""",
        """pub fn offsets(src:bytes) -> by_byte by_cell:word
  return src.u16le[@1], src.u16le[1]
""",
        "offsets",
        (("hex:00010203", {"status": "ok", "result": [513, 770]}),
         ("hex:0001", {"status": "err", "result": None})),
    ),
}


def main(argv: list[str], version: str, revision: str | None = None):
    parser = argparse.ArgumentParser(prog="vive guide", allow_abbrev=False,
                                     description="Read a short offline lesson. Omit TOPIC for a first program.")
    parser.add_argument("topic", nargs="?", choices=tuple(_TOPICS))
    parser.add_argument("--json", action="store_true", help="include source, commands and expected observations as JSON")
    args = parser.parse_args(argv)
    lesson = _TOPICS[args.topic] if args.topic else _OVERVIEW
    topic = args.topic or "overview"
    commands = ["vive check demo.vive", *lesson.queries]
    runs = [{"command": f"vive run demo.vive --entry {lesson.entry} --inputs {inputs}", "expected": expected}
            for inputs, expected in lesson.cases]
    if args.json:
        example = dict(file="demo.vive", source=lesson.source, commands=commands, runs=runs)
        page = dict(topic=topic, topics=list(_TOPICS), version=version, revision=revision,
                    text=lesson.text, example=example)
        print(json.dumps(page, separators=(",", ":")))
        return
    origin = f"revision {revision}" if revision else "source checkout"
    print(f"Vive {version} ({origin}) | {topic}\n")
    print(lesson.text)
    print("\nSave as demo.vive:\n")
    print(lesson.source)
    print(*commands, sep="\n")
    for run in runs:
        print(run["command"])
        print("  " + json.dumps(run["expected"], separators=(",", ":")))
    print("\nvive guide TOPIC [--json]  Topics:", ", ".join(_TOPICS))
