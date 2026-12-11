"""Run typed host calls and compare expected byte frames in Reference and C."""
import ctypes as ct
from dataclasses import dataclass
from itertools import zip_longest
import json
import os
import subprocess


def encode(values):
    return ",".join(map(str, values)) or "-"


@dataclass(frozen=True)
class Frame:
    name: str
    reads: tuple[bytes, ...]
    dst: bytes
    words: tuple[int, ...]
    ok: bool
    after: bytes
    result: int | None = None

    def record(self):
        # "_" means no arguments. "-" is a present but empty byte view.
        reads = "/".join(map(encode, self.reads)) or "_"
        words = encode(self.words) if self.words else "_"
        status = str(int(self.ok))
        if self.result is not None:
            status += f"/{self.result}"
        return " ".join((self.name, reads, encode(self.dst), words, status, encode(self.after)))


def reader(lake="lake"):
    executable = os.environ.get("VIVE_TEST_REFERENCE_CASES")
    return [executable] if executable else [lake, "-q", "exe", "referenceCases"]


def positional_calls(source, calls):
    """Prepare a reader and its stdin, one procedure and its arguments per line."""
    lines = (json.dumps([name, *map(str, args)]) for name, args in calls)
    return [*reader(), "calls", source], "".join(line + "\n" for line in lines).encode()


@dataclass(frozen=True)
class Call:
    name: str
    args: tuple[int | str, ...]
    result: int | None
    after: bytes | None = None
    fuel: int | None = None
    deny: int = -1  # Native history fixtures use -1 for no allocation refusal.

    def run_args(self):
        args = self.args
        if self.fuel is not None:
            args += ("--fuel", self.fuel)
        if self.deny >= 0:
            args += ("--deny-allocation", self.deny)
        return args


def observe_calls(source, calls, core):
    command, data = positional_calls(source, calls)
    rows = subprocess.check_output(command, input=data, cwd=core).splitlines()
    return [json.loads(row) for row in rows]


def check_calls(source, calls, core):
    """Check typed results and byte images. Return the observations in input order."""
    rows = observe_calls(source, ((c.name, c.run_args()) for c in calls), core)
    for call, got in zip(calls, rows, strict=True):
        expected = {"status": "err" if call.result is None else "ok", "result": call.result}
        if call.after is not None:
            expected["mutableBytes"] = [list(call.after)]
        assert got == expected, (call.name, call.run_args(), expected, got)
    return rows


def check_reference(source, frames, records, core, lake="lake"):
    records.write_text("".join(f.record() + "\n" for f in frames))
    subprocess.run([*reader(lake), "frames", source, records], cwd=core, check=True)


def native_rows(executable, rows, *args):
    """Feed space-separated inputs to a native host or its independent control."""
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    return subprocess.check_output([executable, *args], input=data, text=True).splitlines()


def trace_events(fields):
    return [tuple(map(int, field.split(","))) for field in fields]


def owner_trace(row):
    """Decode the outcome, digest, allocation count and releases from owner_trace.h."""
    status, digest, attempts, *events = row.split()
    return int(status), int(digest), int(attempts), trace_events(events)


def check_owner_calls(core, source, entry, host, trials, expected, *, fuel=None):
    """Check native allocation traces and replay the same calls and refusals in Reference."""
    calls = []
    for trial, row in zip(trials, native_rows(host, trials), strict=True):
        args, deny = trial[:-1], trial[-1]
        want = expected(args, deny)
        assert owner_trace(row) == want, (entry, trial, row, want)
        ok, digest, _, _ = want
        calls.append(Call(entry, args, digest if ok else None, fuel=fuel, deny=deny))
    check_calls(source, calls, core)
    return len(calls)


class ByteView:
    """Keep a native pointer and length, their backing storage and guards together."""

    def __init__(self, data, left, right, *, null_empty=False):
        self.left, self.right = left, right
        raw = left + data + right
        self.buffer = ct.create_string_buffer(raw, len(raw))
        pointer = None if not data and null_empty else ct.byref(self.buffer, len(left))
        self.args = (pointer, len(data))

    def check(self, expected, context):
        wanted = self.left + expected + self.right
        actual = self.buffer.raw
        if actual != wanted:
            for offset, (got, want) in enumerate(zip_longest(actual, wanted), start=-len(self.left)):
                if got != want:
                    raise AssertionError(f"{context} byte {offset} expected {want}, got {got}")


def check_native(image, prefix, frames, *, left=b"", right=b"", null_empty=False, sentinel=0xfeed):
    # A refusing call must leave the caller's result slot untouched.
    with_output = {f.name for f in frames if f.result is not None}
    for index, f in enumerate(frames):
        inputs = (*f.reads, f.dst)
        call = getattr(image, prefix + f.name)
        call.argtypes = [ct.c_void_p, ct.c_size_t] * len(inputs) + [ct.c_uint64] * len(f.words)
        call.restype = ct.c_bool
        views = [ByteView(data, left, right + b"\0", null_empty=null_empty) for data in inputs]
        args = [arg for view in views for arg in view.args]
        args.extend(f.words)
        word = ct.c_uint64(sentinel)
        if f.name in with_output:
            call.argtypes += [ct.POINTER(ct.c_uint64)]
            args.append(ct.byref(word))
        context = f"byte frame {index}: {f.name} {f.words}, sizes {tuple(map(len, inputs))}"
        ok = call(*args)
        assert ok == f.ok, f"{context} expected ok={f.ok}, got {ok}"
        expected_word = sentinel if f.result is None else f.result
        assert word.value == expected_word, f"{context} expected word {expected_word}, got {word.value}"
        for i, (view, expected) in enumerate(zip(views, (*f.reads, f.after))):
            view.check(expected, f"{context} view {i}")


def load_frame_image(core, cc, work, source, frames, prefix, flags):
    """Check the expected frames in Reference and build those entries for native replay."""
    directory = work / source.stem
    directory.mkdir()
    check_reference(source, frames, directory / "cases", core)
    names = dict.fromkeys(f.name for f in frames)
    entries = [arg for name in names for arg in (name, prefix + name)]
    subprocess.run([core / ".lake/build/bin/nativeC", "export-many", source, directory, *entries], check=True)
    lib = directory / "probes.so"
    subprocess.run([cc, "-std=c11", *flags, "-shared", "-fPIC", "-I", core / "runtime",
                    *sorted(directory.glob("*.c")), "-o", lib], check=True)
    return ct.CDLL(str(lib))


def check_accesses(core, cc, work, source, rows):
    """Read or edit a byte view with two word arguments and a guarded word result."""
    frames = [Frame(name, (), data, (mode, value), result is not None, after, result)
              for name, data, mode, value, result, after in rows]
    image = load_frame_image(core, cc, work, source, frames, "vive_probe_", ["-O2"])
    for pad in (0, 1, 7):
        check_native(image, "vive_probe_", frames, left=b"\xa5" * pad, right=b"\xb7" * 11,
                     sentinel=0xface879abc218567)
    print(f"{3 * len(frames)} native return, region and canary frames matched")
