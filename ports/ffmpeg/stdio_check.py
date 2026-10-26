#!/usr/bin/env python3
"""Check standalone PCM, image and Y4M output opens on Darwin or Linux.

python3 ports/ffmpeg/stdio_check.py --app /path/to/vive-ffmpeg --report results.json
Use --baseline only with the historical binary to reproduce the three lost inputs.
"""

import argparse
import json
import os
import platform
import resource
import signal
import struct
import subprocess
import tempfile
from pathlib import Path


# The process still does its real libc open. This delay-free interposer merely
# moves the output symlink immediately before that call. The event distinguishes
# a reproduced retarget from an unexercised hook or an ordinary alias refusal.
INTERPOSER = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static void before_write_open(const char *path) {
    static int seen;
    const char *dest = getenv("VIVE_WITNESS_OUTPUT");
    if (seen || !dest || strcmp(path, dest)) return;
    seen = 1;
    int saved = errno;
    const char *next = getenv("VIVE_WITNESS_RETARGET");
    struct stat old, now;
    if (stat(path, &old) || (next && rename(next, path)) || stat(path, &now))
        _exit(121);
    int changed = old.st_dev != now.st_dev || old.st_ino != now.st_ino;
    dprintf(STDERR_FILENO, "STDIO_WITNESS %s\n", changed ? "changed" : "same");
    errno = saved;
}

#ifdef __APPLE__
#define HOOK(name) witness_##name
#define REAL(name) name
#else
#define HOOK(name) name
#define REAL(name) ((__typeof__(name) *)dlsym(RTLD_NEXT, #name))
#endif

#define WRAP_FOPEN(name) \
FILE *HOOK(name)(const char *path, const char *mode) { \
    if (*mode == 'w') before_write_open(path); \
    return REAL(name)(path, mode); \
}

static int needs_mode(int flags) {
#ifdef O_TMPFILE
    if ((flags & O_TMPFILE) == O_TMPFILE) return 1;
#endif
    return flags & O_CREAT;
}

#define WRAP_OPEN(name) \
int HOOK(name)(const char *path, int flags, ...) { \
    if ((flags & O_ACCMODE) != O_RDONLY) before_write_open(path); \
    int mode = 0; \
    if (needs_mode(flags)) { \
        va_list args; va_start(args, flags); mode = va_arg(args, int); va_end(args); \
    } \
    return REAL(name)(path, flags, mode); \
}

WRAP_OPEN(open)
WRAP_FOPEN(fopen)
#ifdef __APPLE__
__attribute__((used, section("__DATA,__interpose")))
static const struct { const void *replacement, *original; } pairs[] = {
    {(const void *)witness_open, (const void *)open},
    {(const void *)witness_fopen, (const void *)fopen}
};
#else
WRAP_OPEN(open64)
WRAP_FOPEN(fopen64)
#endif
"""


def build_hook(work, cc):
    darwin = platform.system() == "Darwin"
    source = work / "before_open.c"
    source.write_text(INTERPOSER)
    library = work / ("witness.dylib" if darwin else "witness.so")
    opts = ["-dynamiclib"] if darwin else ["-shared", "-ldl"]
    subprocess.run([cc, "-std=gnu11", "-fPIC", source, *opts, "-o", library], check=True)
    return library, "DYLD_INSERT_LIBRARIES" if darwin else "LD_PRELOAD"


def format_args(profile, source, dest):
    if profile == "pcm":
        return ["-f", "s16le", "-i", source, "-f", "s16le", dest], bytes(range(128))
    if profile == "image":
        return ["-f", "rawvideo", "-pix_fmt", "rgba", "-video_size", "2x2", "-i", source,
                "-c:v", "qoi", "-f", "image2pipe", dest], bytes(range(16))
    return ["-f", "rawvideo", "-pix_fmt", "yuv420p", "-video_size", "2x2", "-i", source,
            "-f", "yuv4mpegpipe", dest], bytes(range(6))


def valid_output(profile, data, raw):
    if profile == "pcm":
        return data == raw
    if profile == "image":
        # All four pixels have a new alpha, so each requires a QOI RGBA op.
        return data == (b"qoif" + struct.pack(">IIBB", 2, 2, 4, 0) +
                        b"".join(b"\xff" + raw[i:i+4] for i in range(0, 16, 4)) + b"\0"*7 + b"\1")
    header, marker, planes = data.split(b"\n", 2)
    return header.startswith(b"YUV4MPEG2 W2 H2 ") and marker == b"FRAME" and planes == raw


def run(app, args, **kwargs):
    result = subprocess.run([app, *args], stderr=subprocess.PIPE, timeout=15, **kwargs)
    assert result.returncode >= 0 and result.returncode != 121, (args, result.returncode, result.stderr)
    return result


def witness(app, hook, loader, work, profile, route, baseline):
    base = work / f"{profile}-{route}"
    base.mkdir()
    source, neighbor, dest = (base / name for name in ("input", "neighbor", "output"))
    args, raw = format_args(profile, source, dest)
    old = b"old destination\n"*32
    source.write_bytes(raw)
    neighbor.write_bytes(old)
    dest.symlink_to(source if route == "held" else neighbor)
    previous = os.environ.get(loader)
    env = {key: value for key, value in os.environ.items() if not key.startswith("VIVE_WITNESS_")}
    env[loader] = os.pathsep.join([previous, str(hook)]) if previous else str(hook)
    env["VIVE_WITNESS_OUTPUT"] = str(dest)
    if route == "retarget-to-held":
        next_link = base / "next"
        next_link.symlink_to(source)
        env["VIVE_WITNESS_RETARGET"] = str(next_link)
    r = run(app, ["-y", *args], env=env, stdout=subprocess.PIPE)
    events = [s.split()[1] for s in r.stderr.decode(errors="replace").splitlines() if s.startswith("STDIO_WITNESS ")]
    source_preserved = source.read_bytes() == raw
    neighbor_preserved = neighbor.read_bytes() == old
    if route == "retarget-to-held":
        assert events == ["changed"] and os.path.samefile(dest, source), (profile, route, r.stderr)
        assert source_preserved != baseline and neighbor_preserved, (profile, route, r.stderr)
        assert (r.returncode == 0) == baseline, (profile, route, r.stderr)
    elif route == "distinct":
        assert events == ["same"] and source_preserved and not neighbor_preserved, (profile, route, r.stderr)
        assert r.returncode == 0 and valid_output(profile, dest.read_bytes(), raw), (profile, route, r.stderr)
    else:
        assert r.returncode != 0 and source_preserved and neighbor_preserved, (profile, route, r.stderr)
    return {"profile": profile, "route": route, "exit": r.returncode, "open_events": events,
            "source_preserved": source_preserved, "neighbor_preserved": neighbor_preserved,
            "source_bytes_before": len(raw), "source_bytes_after": source.stat().st_size,
            "destination_bytes_after": dest.stat().st_size}


def write_limit():
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
    resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))


def pcm_controls(app, base):
    src, dest = base / "pcm-input", base / "pcm-output"
    raw, old = bytes(range(128)), b"previous\n"*100
    src.write_bytes(raw)
    rows = {}

    def copy(name, path, *, overwrite=True, source=src, **kwargs):
        r = run(app, [*(["-y"] if overwrite else []), "-f", "s16le", "-i", source, "-f", "s16le", path],
                **kwargs)
        assert src.read_bytes() == raw, name
        rows[name] = {"exit": r.returncode}
        return r

    assert copy("exclusive-create", dest, overwrite=False).returncode == 0 and dest.read_bytes() == raw
    dest.write_bytes(old)
    assert copy("exclusive-existing", dest, overwrite=False).returncode != 0 and dest.read_bytes() == old
    assert copy("overwrite-longer", dest).returncode == 0 and dest.read_bytes() == raw
    dest.unlink()
    os.link(src, dest)
    assert copy("hard-link", dest).returncode != 0
    assert copy("same-path", src).returncode != 0
    with src.open("ab") as output:
        assert copy("stdout-held", "-", stdout=output).returncode != 0
    dest.unlink()
    dest.write_bytes(b"prefix")
    with dest.open("ab") as output:
        assert copy("stdout-append", "-", stdout=output).returncode == 0
    assert dest.read_bytes() == b"prefix" + raw
    piped = copy("stdin-stdout", "-", source="-", input=raw, stdout=subprocess.PIPE)
    assert piped.returncode == 0 and piped.stdout == raw
    if Path("/dev/full").exists():
        result = copy("flush-error", "/dev/full")
        mechanism = "dev-full"
    else:
        result = copy("flush-error", base / "write-limit", preexec_fn=write_limit)
        mechanism = "RLIMIT_FSIZE=0"
    assert result.returncode > 0, result.stderr
    rows["flush-error"]["mechanism"] = mechanism
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--app", type=Path, required=True, help="standalone vive-ffmpeg executable")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--baseline", action="store_true", help="require the pre-fix retarget behavior")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-stdio-") as temp:
        work = Path(temp)
        app = args.app.resolve()
        hook, loader = build_hook(work, args.cc)
        cases = [witness(app, hook, loader, work, profile, route, args.baseline)
                 for profile in ("pcm", "image", "y4m") for route in ("held", "distinct", "retarget-to-held")]
        record = {"platform": platform.system(), "arch": platform.machine(), "historical_baseline": args.baseline,
                  "witness": cases, "controls": pcm_controls(app, work)}
    if args.report:
        args.report.write_text(json.dumps(record, indent=2) + "\n")
    print(f"Passed {len(cases)} writable-open witnesses and {len(record['controls'])} PCM controls.")


if __name__ == "__main__":
    main()
