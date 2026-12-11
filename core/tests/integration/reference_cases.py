"""Run typed host calls and compare expected byte frames in Reference and C."""
import ctypes as ct
from dataclasses import dataclass
from itertools import zip_longest
import json
import os
from pathlib import Path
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
    return [executable] if executable else [lake, "env", "lean", "--run", Path(__file__).with_name("ReferenceCases.lean")]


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


def check_calls(source, calls, core):
    """Check typed scalar results and any caller-owned byte image."""
    command, data = positional_calls(source, ((c.name, c.args) for c in calls))
    rows = subprocess.check_output(command, input=data, cwd=core).splitlines()
    for call, row in zip(calls, rows, strict=True):
        expected = {"status": "err" if call.result is None else "ok", "result": call.result}
        if call.after is not None:
            expected["mutableBytes"] = [list(call.after)]
        got = json.loads(row)
        assert got == expected, (call.name, call.args, expected, got)


def check_reference(source, frames, records, core, lake="lake"):
    records.write_text("".join(f.record() + "\n" for f in frames))
    subprocess.run([*reader(lake), "frames", source, records], cwd=core, check=True)


def check_native(image, prefix, frames, *, left=b"", right=b"", null_empty=False):
    # A refusing call must leave the caller's result slot untouched.
    with_output = {f.name for f in frames if f.result is not None}
    for index, f in enumerate(frames):
        inputs = (*f.reads, f.dst)
        call = getattr(image, prefix + f.name)
        call.argtypes = [ct.c_void_p, ct.c_size_t] * len(inputs) + [ct.c_uint64] * len(f.words)
        call.restype = ct.c_bool
        buffers = [ct.create_string_buffer(left + data + right) for data in inputs]
        args = []
        for data, buf in zip(inputs, buffers):
            addr = None if null_empty and not data else ct.byref(buf, len(left))
            args.extend((addr, len(data)))
        args.extend(f.words)
        word = ct.c_uint64(0xfeed)
        if f.name in with_output:
            call.argtypes += [ct.POINTER(ct.c_uint64)]
            args.append(ct.byref(word))
        context = f"byte frame {index}: {f.name} {f.words}, sizes {tuple(map(len, inputs))}"
        ok = call(*args)
        assert ok == f.ok, f"{context} expected ok={f.ok}, got {ok}"
        expected_word = 0xfeed if f.result is None else f.result
        assert word.value == expected_word, f"{context} expected word {expected_word}, got {word.value}"
        for view, (buf, expected) in enumerate(zip(buffers, (*f.reads, f.after))):
            actual = buf.raw
            wanted = left + expected + right + b"\0"
            if actual == wanted:
                continue
            for offset, (got, want) in enumerate(zip_longest(actual, wanted), start=-len(left)):
                if got != want:
                    raise AssertionError(f"{context} view {view} byte {offset} expected {want}, got {got}")
