"""Compare audio/video frame selection, dictionary changes, and printed records."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def render(exe, media, filters, *, output=None):
    args = [exe, "-nostdin", "-nostats", "-hide_banner", "-v", "info", "-y", "-filter_threads", "1"]
    if media == "audio":
        data = struct.pack("<16h", *range(-8, 8))
        args += ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "pipe:0",
                 "-af", ",".join(["asetnsamples=n=4:p=0", *filters]), "-c:a", "pcm_s16le", "-f", "s16le"]
    else:
        data = bytes(range(16))
        args += ["-f", "rawvideo", "-pixel_format", "gray", "-video_size", "2x2", "-framerate", "25",
                 "-i", "pipe:0", "-vf", ",".join(filters), "-fps_mode", "passthrough",
                 "-c:v", "rawvideo", "-pix_fmt", "gray", "-threads:v", "1", "-f", "rawvideo"]
    result = subprocess.run([*args, output or "pipe:1"], input=data, capture_output=True)
    return result, data


def events(stderr):
    records = []
    for line in stderr.splitlines():
        prefix, separator, body = line.partition(b"] ")
        if separator and b"metadata" in prefix and b" @ " in prefix:
            records.append(body)
    return records


def check(stock, candidate):
    cases = (
        ("same_str", "Abc", "Abc", None, True), ("same_str", "Abc", "abc", None, False),
        ("starts_with", "Abcd", "Ab", None, True), ("starts_with", "ab", "abcd", None, False),
        ("ends_with", "Abcd", "cd", None, True), ("ends_with", "ab", "cab", None, False),
        ("equal", "0.00000005", "0", None, True), ("equal", "1", "1.00000011920928955", None, False),
        ("less", "1", "1", None, True), ("less", "2", "1", None, False),
        ("greater", "1", "1", None, True), ("greater", "0", "1", None, False),
        ("less", "0x1p-1tail", "1", None, True), ("less", "bad", "1", None, False),
        ("equal", "nan", "nan", None, False),
        ("expr", "3", "1.25", "FRAMEVAL-USERVAL", True),
        ("expr", "1.25", "1", "VALUE1-VALUE2", False),
        ("expr", "1", "2.5", "VALUE1-VALUE2", True),
        ("less", "-inf", "0", None, True), ("greater", "+inf", "0", None, True),
        ("expr", "nan", "0", "FRAMEVAL", None),
        ("expr", "4294967296", "0", "FRAMEVAL", None),
    )
    selected = mutations = files = refused = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for media, f in (("audio", "ametadata"), ("video", "metadata")):
            for fn, left, right, expr, keep in cases:
                opts = f"select:key=KEY:value={right}:function={fn}" + (f":expr='{expr}'" if expr else "")
                chain = [f"{f}=add:key=key:value={left}", f"{f}={opts}"]
                payloads = []
                for exe in (stock, candidate):
                    result, data = render(exe, media, chain)
                    if result.returncode or (keep is not None and result.stdout != (data if keep else b"")):
                        raise ValueError(f"{exe} {media} {opts}: {result.stderr.decode()}")
                    payloads.append(result.stdout)
                if payloads[0] != payloads[1]:
                    raise ValueError(f"{media} {opts}: different frame selection")
                selected += 1

            for opts, wanted in (
                (["add:key=Case:value=first", "add:key=case:value=unused", "print:key=CASE"], b"CASE=first"),
                (["modify:key=missing:value=ignored", "print"], None),
                (["add:key=Case:value=first", "modify:key=case:value=changed", "print"], b"case=changed"),
                (["add:key=x:value=text", "delete:key=x:value=ex:function=starts_with", "print"], b"x=text"),
                (["add:key=x:value=text", "delete:key=x:value=xt:function=ends_with", "print"], None),
                (["add:key=x:value=one", "add:key=y:value=two", "delete", "print"], None),
                (["add:key=x:value=one", "add:key=y:value=two", "print"], b"y=two"),
            ):
                observed = []
                for exe in (stock, candidate):
                    result, data = render(exe, media, [f"{f}={option}" for option in opts])
                    lines = events(result.stderr)
                    if result.returncode or result.stdout != data or (wanted and lines.count(wanted) != 4):
                        raise ValueError(f"{media} {opts}: {result.stderr.decode()}")
                    if wanted is None and lines:
                        raise ValueError(f"{media} {opts}: unexpected dictionary entries {lines}")
                    observed.append(lines)
                if observed[0] != observed[1]:
                    raise ValueError(f"dictionary print order differs in {media} {opts}")
                mutations += 1

            for length in (5, 119, 200, 4096):
                value = "A" * length
                add = f"{f}=add:key=LongKey:value={value}"
                printf = f"{f}=print:key=LongKey"
                short, data = render(stock, media, [f"{f}=add:key=LongKey:value=X", printf])
                short.check_returncode()
                headers = [line for line in events(short.stderr) if line.startswith(b"frame:")]
                if len(headers) != 4:
                    raise ValueError(f"{media}: four frame headers expected")
                expected = b"".join(h + b"\nLongKey=" + value.encode() + b"\n" for h in headers)
                if length < 119:
                    base = work / "stock.txt"
                    run, _ = render(stock, media, [add, printf + f":file={base}"])
                    run.check_returncode()
                    if base.read_bytes() != expected:
                        raise ValueError(f"{media}: short upstream file differs from log")
                for direct in (0, 1):
                    dest = work / "metadata.txt"
                    run, _ = render(candidate, media, [add, printf + f":file={dest}:direct={direct}"])
                    run.check_returncode()
                    if dest.read_bytes() != expected or run.stdout != data:
                        raise ValueError(f"{media}: incomplete {length}-byte metadata value")
                    files += 1
                run, _ = render(candidate, media, [add, printf + ":file=-"], output=work / "data")
                run.check_returncode()
                if run.stdout != expected or (work / "data").read_bytes() != data:
                    raise ValueError(f"{media}: pipe destination lost metadata or media")
                files += 1

            for opts in ("select", "add:key=x", "print:function=expr", "select:key=x:function=expr:expr='1+'",
                         "print:file=" + str(work / "unknown" / "out")):
                results = [render(exe, media, [f"{f}={opts}"])[0] for exe in (stock, candidate)]
                if not results[0].returncode or results[0].returncode != results[1].returncode or any(r.stdout for r in results):
                    raise ValueError(f"{media}: expected matching refusal for {opts}")
                refused += 1
    print(f"{selected} selections, {mutations} dictionary/log comparisons, {files} exact file/pipe outputs, {refused} refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--api", action="store_true", help="check public AVFrame selection and release")
    args = parser.parse_args()
    check(args.stock, args.candidate)
    if args.api:
        from avfilter.linked_tests import linked_tests
        source = Path(__file__).resolve().with_name("check_frame.c")
        with tempfile.TemporaryDirectory() as tmp:
            outputs = []
            for exe in (args.stock, args.candidate):
                binary, = linked_tests(exe.resolve().parent, Path(tmp), [source])
                outputs.append(subprocess.check_output([binary], text=True))
            if outputs[0] != outputs[1]:
                raise ValueError("different selected/dropped frame ownership")
            print(outputs[1], end="")
