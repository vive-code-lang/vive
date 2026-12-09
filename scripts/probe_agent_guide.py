"""Print a writing prompt, grade a reviewed Vive response or compare two sets."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys
import tempfile

from check_agent_guide import CORE, GUIDE, SURFACE, U, observe


@dataclass(frozen=True)
class Task:
    request: str
    entry: str
    cases: list
    caller: str = ""


TASKS = {
    "price": Task(
        "Use a braced Surface value module. Define domains Cents from 0 to 999 and Percent "
        "from 0 to 100. Public sale takes price:Cents and off:Percent, returning Cents. "
        "Round the discounted price down to whole cents. No valid input should trap.",
        "sale",
        [((p, d), p * (100 - d) // 100) for p in (0, 5, 199, 999) for d in (0, 17, 99, 100)]
        + [((1000, 100), None), ((0, 101), None)],
    ),
    "cursor": Task(
        "Use indented procedures. Public decode takes src:bytes and edits a word cursor p. "
        "Return two words tag and size. At p read a single byte tag then an unsigned 32-bit "
        "little-endian size. Advance p by 5 only after both succeed. On a short read refuse "
        "without publishing results or changing p. Include no host code.",
        "observe",
        [(("hex:ff0102030405", 0), 0xff04030201), (("hex:ff0102030405", 1), 0x0105040302),
         (("hex:ff0102030405", 2), U), (("hex:00", U), U), (("hex:", 0), U)],
        """fn observe(input:bytes, start:word) -> :word
  at := start
  if try decode(input, edit at, kind, length)
    guard at == start + 5
    return (kind << 32) | length
  guard at == start
  return word.max
""",
    ),
    "offsets": Task(
        "Use an indented public pair with src:bytes and three words base, delta and cell. "
        "Return two words decoded as 48-bit big-endian unsigned integers. The first "
        "starts base + delta bytes from the origin. The second is at zero-based cell "
        "number cell. Declare one local byte layout alias. Index through it for both "
        "reads, without scaling indices or slicing. Refuse on overflow or a short "
        "field. Ignore unused trailing bytes.",
        "pair",
        [(("hex:000102030405060708090a0b0c", 1, 2, 1), [0x030405060708, 0x060708090a0b]),
         (("hex:00010203040506", 1, 0, 0), [0x010203040506, 0x000102030405]),
         (("hex:00010203040506", 2, 0, 0), None),
         (("hex:00010203040506", 0, 0, 1), None),
         (("hex:00010203040506", U, 1, 0), None)],
    ),
    "publish": Task(
        "Use indented procedures. Public put takes an editable mutbytes destination dst, then "
        "x:word. Publish one word written on both success and refusal. Write bytes 0xa5 then "
        "the low byte of x at positions 0 and 1, in order. If a position is missing refuse with "
        "the count already written. Preserve the completed prefix and all other bytes.",
        "observe",
        [((n, x), [min(n, 2), 165 if n else 99, x % 256 if n > 1 else 99])
         for n in range(4) for x in (0, 300, U)],
        """private fn attempt(edit output:mutbytes, x:word) -> :word
  if try invoke put(output, x, count)
    guard output.len >= 2
    return count
  else
    guard output.len < 2
    return count
fn observe(n x:word) -> count first second:word
  let out:u8[3] = .(99 99 99)
  written := attempt(edit out[..n], x)?
  guard out[2] == 99
  return written, word(out[0]), word(out[1])
""",
    ),
    "filter": Task(
        "Use indented procedures. Define a copyable struct Reading with word fields day and "
        "units. Public total takes a shared slice of Reading and a word key. Count units only "
        "from matching days. Empty sum is zero. Refuse on unsigned word overflow. "
        "No copying or changing the collection.",
        "observe",
        [((0, 7, U), 0), ((3, 7, 17), 18), ((3, 3, U), 5), ((3, 9, U), 0), ((3, 7, U), None)],
        """fn observe(n k amount:word) -> :word
  let xs:Reading[3] = .(Reading(7, 1), Reading(3, 5), Reading(7, amount))
  return total(xs[..n], k)?
""",
    ),
    "map": Task(
        "Use indented procedures and the standard owned hash map. Public add_points edits "
        "a HashMap<word,word> and takes word key and word points. Insert points under an "
        "absent key. For an existing key add with overflow refusal, leaving the old value "
        "intact on overflow. Preserve the map on either exit. No returned value.",
        "observe",
        [((a, b), a + b if a + b <= U else a)
         for a, b in ((0, 0), (8, 2), (0, U), (1, U), (U, 1), (U-1, 1))],
        """import std/owned_hash_map.vive
fn observe(a b:word) -> :word
  using t:HashMap<word,word> = map_init(0)?
  k := 19
  add_points(edit t, k, a)?
  add_points(edit t, 3, 4)?
  if try add_points(edit t, k, b)
    guard b <= word.max - a
  else
    guard b > word.max - a
  guard map_len(&t)? == 2
  return map_copy(&t, &k)?
""",
    ),
    "borrow": Task(
        "Use indented procedures. Define generic record Entry<T> with word field version and "
        "payload of type T. Public borrow_payload takes a shared reference to Entry<T> and a "
        "word minimum. Return a read-only reference to the payload if the version is at least "
        "minimum, else refuse. Work even when T owns resources. No allocation or copying.",
        "observe",
        [((k,), 53 if k <= 7 else None) for k in (0, 7, 8, U)],
        """fn observe(threshold:word) -> :word
  let data:owner
  owner.from data 53 ?
  using row := Entry<owner>(7, move data)
  v := borrow_payload(&row, threshold)?
  let seen:word
  ref.load seen v 0 ?
  return seen
""",
    ),
    "lane": Task(
        "Write lane(a b index amount:word) -> :word. Initialize a local two-element "
        "array of records with values a and b. Bind a caller local row_0 to amount. "
        "In a reusable fragment, use an indexed edit whose private generated name "
        "would also print as row_0. Add the caller's row_0 to the selected value. "
        "Return the two resulting values XORed together. Refuse an invalid index or "
        "overflow. Keep the outer name and avoid copying the array.",
        "lane",
        [((3, 5, 0, 1), 1), ((3, 5, 1, 1), 5), ((3, 5, 1, 0), 6),
         ((0, 0, 2, 0), None), ((U, 0, 0, 1), None), ((U, 0, 1, 1), U - 1)],
    ),
    "store": Task(
        "Use physical Core. Write proc patch with live inputs dst:mutbytes, at:word, "
        "value:word and no fresh outputs. At byte offset at, store a little-endian "
        "24-bit field. Refuse an oversized value or missing bytes without any edit. "
        "Retain all three inputs on either exit. Use primitives only.",
        "observe",
        [((0, 0), [1, 4]), ((1, 0xfedcba), [1, 0x01badcfe]),
         ((2, 0), [0, 0x01020304]), ((0, 2**24), [0, 0x01020304]),
         ((U, 1), [0, 0x01020304])],
        """fn observe(p v:word) -> ok contents:word
  let buf:u8[4] = .(1 2 3 4)
  if try invoke patch(buf[..], p, v) return 1, buf.u32be[0]
  return 0, buf.u32be[0]
""",
    ),
    "offer": Task(
        "Use an indented public offer taking an edited Vector<owner> followed by a "
        "transferred owner. Append only if its first word is nonzero and the vector "
        "has spare capacity. Never grow the vector. Return no value on success. "
        "On refusal return the offered owner intact and leave the vector unchanged.",
        "observe",
        [((capacity, v), [int(capacity > 1 and v != 0), v])
         for capacity in (1, 2) for v in (0, 31, U)],
        """import std/owned_vector.vive
fn observe(capacity v:word) -> accepted value:word
  using q:Vector<owner> = vector_init(capacity)?
  let a b:owner
  owner.from a 27 ?
  using on fail a
    vector_push_reserved(edit q, move a)?
  owner.from b v ?
  if try offer(edit q, move b)
    guard q.len == 2
    first := &q[0]
    guard first[0] == 27
    last := &q[1]
    return 1, last[0]
  using b
  guard q.len == 1
  first := &q[0]
  guard first[0] == 27
  return 0, b[0]
""",
    ),
}


def grade(name, source, native):
    task = TASKS[name]
    if name == "price":
        subprocess.run([SURFACE, "check", source], check=True)
    subprocess.run([CORE, "check", source], check=True)
    with tempfile.TemporaryDirectory(prefix="vive-response-") as tmp:
        file = Path(tmp) / "submission.vive"
        file.write_bytes(source.read_bytes())
        if task.caller:
            file = Path(tmp) / "client.vive"
            file.write_text("import submission.vive\n" + task.caller, encoding="utf-8")
            subprocess.run([CORE, "check", file], check=True)
        for inputs, expected in task.cases:
            observe(file, task.entry, inputs, expected, native)
    print(f"{name} passed {len(task.cases)} cases")


def compare(tasks, before, after, native):
    """Keep failures in the denominator. Compare sizes only on matched successes."""
    import tiktoken

    encoder = tiktoken.get_encoding("o200k_base")

    def attempt(directory, name):
        source = directory / (name + ".vive")
        if not source.exists():
            return "missing", 0
        args = [sys.executable, __file__, "grade", name, source]
        if native:
            args.append("--native")
        run = subprocess.run(args, capture_output=True, text=True)
        if run.returncode:
            print(f"{source} exited {run.returncode}\n{run.stdout}{run.stderr}", file=sys.stderr)
            return "failed", 0
        return "passed", len(encoder.encode_ordinary(source.read_text(encoding="utf-8")))

    matched = old_pass = new_pass = old_cost = new_cost = 0
    print("Task\tBefore\tAfter\tSource tokens before\tSource tokens after")
    for name in tasks:
        old, a = attempt(before, name)
        new, b = attempt(after, name)
        old_pass += old == "passed"
        new_pass += new == "passed"
        if old == new == "passed":
            matched += 1
            old_cost += a
            new_cost += b
        print(f"{name}\t{old}\t{new}\t{a or '-'}\t{b or '-'}")
    print(f"Passed {old_pass}/{len(tasks)} before and {new_pass}/{len(tasks)} after. Both passed {matched}.")
    print(f"Matched answers used {old_cost} source tokens before and {new_cost} after (o200k_base).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    prompt = commands.add_parser("prompt", help="print the guide and one task without the grader")
    prompt.add_argument("task", choices=TASKS)
    prompt.add_argument("--guide", type=Path, default=GUIDE)
    score = commands.add_parser("grade", help="check the public caller and independent expectations")
    score.add_argument("task", choices=TASKS)
    score.add_argument("source", type=Path)
    score.add_argument("--native", action="store_true")
    pair = commands.add_parser("compare", help="grade TASK.vive in each directory and compare source size")
    pair.add_argument("before", type=Path)
    pair.add_argument("after", type=Path)
    pair.add_argument("--tasks", choices=TASKS, nargs="+", default=list(TASKS))
    pair.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.command == "prompt":
        print("Use only the following reference. Do not use tools, other agents or outside files. "
              "Return one complete Vive source file without fences or explanation.\n")
        print(args.guide.read_text(encoding="utf-8"))
        print("Task\n" + TASKS[args.task].request)
    elif args.command == "grade":
        try:
            grade(args.task, args.source, args.native)
        except subprocess.CalledProcessError as error:
            if error.stdout:
                sys.stderr.buffer.write(error.stdout)
            raise SystemExit(error.returncode)
        except ValueError as error:
            raise SystemExit(str(error))
    else:
        compare(args.tasks, args.before, args.after, args.native)


if __name__ == "__main__":
    main()
