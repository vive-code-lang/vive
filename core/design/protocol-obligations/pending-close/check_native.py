"""Build the checked close worker and compare its socket handoffs with the Rust control."""
import argparse
import datetime
import json
import os
from pathlib import Path
import signal
import subprocess

HERE = Path(__file__).resolve().parent
MISUSES = {
    "resubmit": ("p:PendingClose q?:PendingClose ok q err p",
                 "call submit p q ?", "expected LiveClose, found PendingClose"),
    "release_before_answer": ("p:PendingClose result?:word ok result err p",
                               "call release p result ?", "expected AnsweredClose, found PendingClose"),
    "forget": ("p:PendingClose ok - err p", "drop p", "no implicit disposer"),
    "release_twice": ("h:AnsweredClose first?:word second?:word ok first second err -",
                      "call release h first ?\n  call release h second ?", "'h' is not definitely live"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    core, out = args.core.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    receipts = out / "commands.jsonl"
    bin_dir = core / ".lake/build/bin"
    rustc = os.environ.get("RUSTC", "rustc")

    def run(name, argv, *, expected=0, env=None):
        argv = list(map(str, argv))
        now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
        start = now()
        p = subprocess.Popen(argv, cwd=HERE, env=os.environ | (env or {}), text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        try:
            stdout, stderr = p.communicate(timeout=60)
            timed_out = False
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            stdout, stderr = p.communicate()
            timed_out = True
        try:
            os.killpg(p.pid, 0)
            group_closed = False
        except ProcessLookupError:
            group_closed = True
        row = dict(name=name, argv=argv, cwd=str(HERE), pid=p.pid, affinity=sorted(os.sched_getaffinity(0)),
                   env=env or {}, start=start, finish=now(), code=p.returncode, group_closed=group_closed,
                   timed_out=timed_out,
                   stdout=stdout, stderr=stderr)
        with receipts.open("a") as f:
            f.write(json.dumps(row) + "\n")
        if p.returncode != expected or not group_closed:
            raise RuntimeError(f"{name} returned {p.returncode}, group closed {group_closed}\n{stderr}")
        return stdout, stderr

    run("check", [bin_dir / "vive", "check", HERE / "drive.vive"])
    (out / "ticket.vive").write_bytes((HERE / "ticket.vive").read_bytes())
    for name, (signature, body, diagnostic) in MISUSES.items():
        source = out / f"{name}.vive"
        source.write_text(f"import ticket.vive\nproc bad in {signature}\n  {body}\n  return ok\nend\n")
        _, err = run(name, [bin_dir / "vive", "check", source], expected=1)
        if diagnostic not in err:
            raise RuntimeError(f"{name} failed at a different site\n{err}")

    export = [bin_dir / "nativeC", "export", HERE / "drive.vive", "drive", "vive_drive"]
    source, _ = run("export", [*export, "--trust-foreign-module", HERE / "drive.vive",
                               "--trust-foreign-module", HERE / "ticket.vive"])
    generated = out / "worker.c"
    generated.write_text(source)
    rust = [rustc, "--edition=2024", "-O", "-C", "codegen-units=1", HERE / "socket_future.rs"]
    run("rust-version", [rustc, "-Vv"])
    run("rust-build", [*rust, "-o", out / "rust-control"])
    control, _ = run("rust-control", [out / "rust-control"])
    retained = [line for line in control.splitlines() if not line.startswith("restart ")]
    if len(retained) != 9 or "restart AfterPending submissions=2 releases=1" not in control.splitlines():
        raise RuntimeError(f"incomplete Rust witness\n{control}")

    for profile, cc, flags in [
        ("ordinary", "clang-18", ["-O3"]),
        ("c-san", "gcc-13", ["-O1", "-g", "-fno-omit-frame-pointer",
                              "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]),
    ]:
        obj, executable = out / f"worker-{profile}.o", out / f"native-{profile}"
        run(f"{profile}-compile", [cc, "-std=c11", "-fPIC", *flags, "-I", core / "runtime",
                                   "-c", generated, "-o", obj])
        link = ["-C", f"link-arg={obj}"]
        env = {}
        if profile == "c-san":
            link += ["-C", "link-arg=-lasan", "-C", "link-arg=-lubsan"]
            asan, _ = run("asan-path", [cc, "-print-file-name=libasan.so"])
            env = dict(LD_PRELOAD=asan.strip(), ASAN_OPTIONS="detect_leaks=1:halt_on_error=1:abort_on_error=1",
                       UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")
        run(f"{profile}-link", [*rust, "--cfg", "vive_native", *link, "-o", executable])
        observed, _ = run(f"{profile}-socket", [executable], env=env)
        if observed.splitlines() != retained:
            raise RuntimeError(f"{profile} disagrees with the Rust control\n{observed}")
        print(f"{profile}: eight handoffs and the two-endpoint control matched")

    mutation = HERE / "early-release.vive"
    source, _ = run("export-early", [bin_dir / "nativeC", "export", mutation, "drive", "vive_drive",
                                    "--trust-foreign-module", mutation, "--trust-foreign-module", HERE / "ticket.vive"])
    early_c, early_obj, early_exe = out / "early.c", out / "early.o", out / "early"
    early_c.write_text(source)
    run("early-compile", ["clang-18", "-std=c11", "-O3", "-fPIC", "-I", core / "runtime",
                          "-c", early_c, "-o", early_obj])
    run("early-link", [*rust, "--cfg", "vive_native", "-C", f"link-arg={early_obj}", "-o", early_exe])
    early, _ = run("early-observation", [early_exe, "--observe-early-release"])
    print(early, end="")


if __name__ == "__main__":
    main()
