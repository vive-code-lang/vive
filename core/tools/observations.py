"""Compare public observations and replay the input responsible for a mismatch."""
import argparse
import base64
from collections.abc import Mapping
from dataclasses import dataclass
import json
import math
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from typing import Protocol


@dataclass(frozen=True)
class Difference:
    path: tuple[str | int, ...]
    expected: object
    actual: object
    kind: str = "value"

    def as_dict(self):
        return dict(path=list(self.path), expected=self.expected, actual=self.actual, kind=self.kind)

    def __str__(self):
        where = "$"
        for part in self.path:
            if isinstance(part, str) and part.isidentifier():
                where += "." + part
            else:
                where += f"[{part!r}]"
        return f"{where} ({self.kind}) expected {self.expected!r}, observed {self.actual!r}"


def _scalar(value):
    if isinstance(value, float) and not math.isfinite(value):
        return "f64:0x" + struct.pack(">d", value).hex()
    if isinstance(value, (Mapping, bytes, list, tuple)):
        return f"{type(value).__name__} with {len(value)} entries"
    return value


def first_difference(expected, actual, path=()):
    """Walk record fields in reference order and sequence elements in index order.

    Keys name fields. Represent an observable order (e.g. callback order) as
    a sequence. Floats compare by bits including signed zero and NaN payloads.
    """
    if type(expected) is not type(actual):
        return Difference(path, type(expected).__name__, type(actual).__name__, "type")
    if isinstance(expected, Mapping):
        for key, value in expected.items():
            if key not in actual:
                return Difference((*path, key), _scalar(value), None, "missing")
            found = first_difference(value, actual[key], (*path, key))
            if found:
                return found
        for key in actual:
            if key not in expected:
                return Difference((*path, key), None, _scalar(actual[key]), "extra")
    elif isinstance(expected, (list, tuple, bytes)):
        if isinstance(expected, bytes):
            # A failed capture can have a long common prefix of audio or pixels.
            step = 65536
            end = min(len(expected), len(actual))
            for start in range(0, end, step):
                stop = min(start + step, end)
                if expected[start:stop] != actual[start:stop]:
                    i = next(i for i in range(start, stop) if expected[i] != actual[i])
                    return Difference((*path, i), expected[i], actual[i])
        else:
            for i, (x, y) in enumerate(zip(expected, actual)):
                found = first_difference(x, y, (*path, i))
                if found:
                    return found
        if len(expected) != len(actual):
            return Difference(path, len(expected), len(actual), "length")
    elif isinstance(expected, float):
        if struct.pack(">d", expected) != struct.pack(">d", actual):
            return Difference(path, _scalar(expected), _scalar(actual))
    elif expected != actual:
        return Difference(path, expected, actual)
    return None


@dataclass(frozen=True)
class Case:
    directory: Path
    adapter: str
    options: dict
    data: bytes
    difference: Difference


class Replay(Protocol):
    def __call__(self, stock_build: Path | None, build: Path, case: Path | Case,
                 *, reduce: Path | None = None) -> dict: ...


class Observer(Protocol):
    replay: Replay

    def focused(self, stock_build: Path, build: Path, samples: Path | None) -> int: ...


class InvalidInput(ValueError):
    """The baseline cannot exercise the requested observation with this input."""


def save_case(directory, adapter, options, data, difference):
    """Publish metadata and exact input together, including on repeated captures."""
    root = Path(directory)
    root.mkdir(parents=True, exist_ok=True)
    payload = dict(adapter=adapter, options=options, difference=difference.as_dict(),
                   input_base64=base64.b64encode(data).decode("ascii"))
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        file = Path(tmp) / "case.json"
        file.write_text(json.dumps(payload, indent=2, allow_nan=False) + "\n")
        file.replace(root / "case.json")
    return Case(root, adapter, options, data, difference)


def report_failure(adapter, options, data, difference):
    path = Path(tempfile.mkdtemp(prefix=f"{adapter}-case-"))
    save_case(path, adapter, options, data, difference)
    print(f"{difference}\nSaved {adapter} case to {path}", file=sys.stderr)
    return 1


def load_case(directory):
    body = json.loads((Path(directory) / "case.json").read_text())
    diff = body["difference"]
    diff["path"] = tuple(diff["path"])
    return Case(Path(directory), body["adapter"], body["options"],
                base64.b64decode(body["input_base64"], validate=True), Difference(**diff))


def deletions(items):
    """Propose contiguous deletions from coarse chunks down to individual elements."""
    width = len(items)
    while width:
        for i in range(0, len(items), width):
            yield items[:i] + items[i + width:]
        width //= 2


def _field(diff):
    if diff.kind == "exit":
        return diff.kind, diff.path, diff.expected, diff.actual
    return diff.kind, diff.path


def run_case(case, adapter, compare, *, reduce=None, candidates=None, identity=_field):
    """Replay the original input. Optionally save a shorter witness to the same difference.

    The adapter can propose valid smaller inputs (for example, whole packets)
    and identify a field across proposals that renumber its sequence position.
    InvalidInput rejects a proposal that the stock build cannot exercise.
    """
    if not isinstance(case, Case):
        case = load_case(case)
    if case.adapter != adapter:
        raise ValueError(f"expected a {adapter} case, found {case.adapter}")
    data = case.data
    diff = compare(case.options, data)
    if reduce is None:
        return {"first_difference": diff.as_dict() if diff else None}
    if case.directory.resolve() == Path(reduce).resolve():
        raise ValueError("choose a separate output directory for the reduced case")

    target = identity(case.difference)
    if diff is None or identity(diff) != target:
        raise ValueError(f"original mismatch no longer reproduced: {diff}")
    while True:
        proposals = candidates(case.options, data) if candidates else deletions(data)
        for proposal in proposals:
            if len(proposal) >= len(data):
                continue
            try:
                found = compare(case.options, proposal)
            except InvalidInput:
                continue
            if found is not None and identity(found) == target:
                data, diff = proposal, found
                break
        else:
            save_case(reduce, case.adapter, case.options, data, diff)
            return {"first_difference": diff.as_dict(), "reduced_case": str(reduce), "bytes": len(data)}


def replay_main(replay, argv=None):
    """Replay a captured public consumer input against supplied builds."""
    parser = argparse.ArgumentParser(prog="./dev replay", description=replay_main.__doc__)
    parser.add_argument("case", type=Path, help="directory containing case.json")
    parser.add_argument("--stock", type=Path, help="reference build (required for stock comparisons)")
    parser.add_argument("--build", type=Path, required=True, help="candidate build")
    parser.add_argument("--reduce", type=Path, metavar="OUT", help="write a reduced case to a separate directory")
    args = parser.parse_args(argv)
    try:
        report = replay(args.case, args.stock, args.build, reduce=args.reduce)
    except (KeyError, ValueError, TypeError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, indent=2))
    return int(args.reduce is None and report["first_difference"] is not None)
