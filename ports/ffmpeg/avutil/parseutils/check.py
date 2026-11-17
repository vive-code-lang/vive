"""Compare the registered libavutil string, date and format parsers."""
import argparse
import os
import signal
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def cases():
    for s in ("", "1", "1:2", "1:-2", "+1:2", " 1: 2", "1 :2", "1:2 ", "5:", "1:0",
              "-2147483648:0", "2147483649:3", "999999999999999999999999:2",
              "123:x", "30000/1001", "1+2", "lte(2,4)", "-NAN", "inf", "1/0", "0/0",
              "ntsc", "pal", "NTSC", "ntsc-film", "spal", "0.0000001", "0.023456789"):
        yield "r " + s
    for s in ("", "qcif", "ntsc", "ntsc-film", "hd1080", "4kscope", "uhd4320", "VGA",
              "10x20", "10:20", "8 9", "1+2", "0q2", "-1x2", "10xx20", "3x5 ",
              "4294967297x5", "999999999999999999999999999999x5", "1x4294967297"):
        yield "s " + s
    for s in ("", "#", "0x", "fff", "001122", "00112233", "#001122", "0x00112233",
              "#+0ABCD", "# 0xABC", "0x-00001", "red@0", "Red@1", "Blue@0.5",
              "ivory@.999", "salmon@0x80", "black@255", "ffff00@bad", "red@",
              "darkgoldenrod", "yellowgreen", "not-a-color", "00ab0z", "0XAA0000",
              "red@NaN", "0xAABBCCDD@2", "yellow@0xFF", "a" * 127, "b" * 128):
        yield "c " + s
    for s in ("", "?", "x", "?x=a+b&test=two", "x&", "a=b&", "x=first&x=ignored",
              "q=%20+a&k=12", "k=last-value", "p" * 130 + "=2&x=three"):
        yield "f " + s
    for s in ("", "1970-01-01T00:00:00Z", "2024-02-29 23:59:59.999999Z",
              "20240301T000000+01:30", "2024-11-03T01:30:00", "invalid", "0s",
              "-01:02:03.004", "35ms", "750000us", "1.123456789", "9223372036854775808s"):
        yield "t " + s


def compile_client(build, exe):
    argv = client_link(build)
    argv[argv.index("-o") + 1] = exe
    argv[1:1] = ["-I.", "-Isrc", str(HERE / "check.c")]
    subprocess.run(argv, cwd=build, check=True)
    return exe


def bounded_diagnostics(stock, selected):
    """A length-delimited source may stop before the rest of the caller's string."""
    old, new = stock.splitlines(), selected.splitlines()
    if len(old) != len(new):
        raise ValueError(("different transcript lengths", len(old), len(new)))
    bounded = 0
    for i, (expected, actual) in enumerate(zip(old, new)):
        if expected == actual:
            continue
        if i + 1 >= len(old) or not old[i + 1].startswith(b"color ") or old[i + 1] != new[i + 1]:
            raise ValueError((expected, actual))
        record, limit, status, _, _ = old[i + 1].rsplit(b" ", 4)
        source = record[len(b"color "):]
        length = int(limit)
        marker = b"' in '"
        if (not expected.startswith(b"log 16 Invalid alpha value specifier '")
                or not expected.endswith(marker + source + b"'") or status != b"-22"
                or not 0 <= length < len(source)):
            raise ValueError((expected, actual))
        want = expected[:-(len(source) + 1)] + source[:length] + b"'"
        if actual != want:
            raise ValueError((want, actual))
        bounded += 1
    return bounded


def bounded_windows(stock, selected):
    for source, line in (("aAbBcC", b"window 0 aabbccff"), ("red@oops", b"window -22 ff0000ff")):
        for arm, exe in (("stock", stock), ("surface", selected)):
            run = subprocess.run([exe, source], capture_output=True)
            if arm == "stock" and run.returncode in (-signal.SIGBUS, -signal.SIGSEGV):
                print(f"{arm} {source!r} accessed the protected page ({run.returncode}).")
                continue
            run.check_returncode()
            if run.stdout.splitlines()[-1] != line:
                raise ValueError((arm, source, line, run.stdout))


def compare(stock, vive, work):
    data = ("\n".join(cases()) + "\n").encode()
    available = set(subprocess.check_output(["locale", "-a"], text=True).splitlines())
    for name in ("C", "de_DE.UTF-8", "fr_FR.UTF-8", "C.utf8"):
        if name not in available:
            continue
        env = os.environ | {"LC_ALL": name, "TZ": "UTC0"}
        outputs = []
        for arm, exe in (("stock", stock), ("vive", vive)):
            run = subprocess.run([exe], input=data, env=env, capture_output=True)
            (work / f"{arm}-{name}.txt").write_bytes(run.stdout)
            (work / f"{arm}-{name}.stderr").write_bytes(run.stderr)
            run.check_returncode()
            outputs.append(run.stdout)
        bounded = bounded_diagnostics(*outputs)
        rows = len(outputs[0].splitlines())
        print(f"{name}: {rows} public observations, {bounded} diagnostics constrained to the supplied color span.")
    if os.name == "posix":
        bounded_windows(stock, vive)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    stock = compile_client(args.stock.resolve(), work / "stock-client")
    vive = compile_client(args.vive.resolve(), work / "surface-client")
    compare(stock, vive, work)
