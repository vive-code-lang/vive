"""The original generated frame index, generated POSIX host and native control hosts."""
from contextlib import redirect_stdout
import sys

from common import HISTORY, history, process_sample


def binaries(b, kind):
    pipeline = HISTORY / "pipeline"
    index = b.object(b.emit("index", [], tool="pipelineC"), "index")
    host = b.object(pipeline / "driver.c", "pipeline-host")
    cpp = b.object(pipeline / "kernels.cpp", "cpp-index", cpp=True)
    rust = b.rust_object(pipeline / "kernels.rs", "rust-index")
    programs = {
        "vive-index": b.link("vive-index", [host, index]),
        "cpp-index": b.link("cpp-index", [host, cpp]),
        "rust-index": b.link("rust-index", [host, rust]),
        "cpp-app": b.link("cpp-app", [b.object(pipeline / "host.cpp", "cpp-host", cpp=True), cpp], cpp=True),
        "rust-app": b.out / "rust-app",
    }
    b.run([b.rust, "--edition=2021", "-Copt-level=3", "-Cpanic=abort", "-Clink-arg=" + str(rust),
           pipeline / "host.rs", "-o", programs["rust-app"]])
    if kind == "host":
        generated = b.object(b.emit("host", [], tool="hostC"), "generated-host",
                             flags=["-I", HISTORY / "host"])
        adapter = b.object(HISTORY / "host/adapter.c", "adapter")
        programs["vive-host"] = b.link("vive-host", [generated, adapter, index])
    return programs


def batch(b, kind):
    sys.path.insert(0, str(HISTORY / "pipeline"))
    original = history("batch_pipeline", "pipeline/run.py")
    if b.args.batch_products:
        names = ["vive-index", "cpp-index", "rust-index", "cpp-app", "rust-app"]
        if kind == "host":
            names.append("vive-host")
        programs = {name: b.args.batch_products.resolve() / name for name in names}
    else:
        programs = binaries(b, kind)
    with redirect_stdout(sys.stderr):
        expected, jobs, entries = original.corpus(b.out, job_count=32, widths=(1, 7, 23, 79, 251))
    src, dst = b.out / "input.batch", b.out / "output.index"
    rows = []
    for workers, passes in [(1, 1), (2, 1), (2, 4)]:
        for arm, exe in programs.items():
            p, process_ns = process_sample(exe, [src, dst, str(workers), str(passes)])
            stage_ns, calls, stored = map(int, p.stdout.split())
            if (calls, stored) != (jobs * passes, entries) or dst.read_bytes() != expected:
                raise ValueError(f"{arm}: wrong complete batch index or reported work")
            rows.append(dict(implementation=arm, workers=workers, passes=passes, jobs=jobs,
                             offsets=entries, stage_ns=stage_ns, process_ns=process_ns,
                             executable=b.sizes(exe, symbol="vive_index")))
    return rows


def host_events(b):
    """Exercise Linux FIFOs, interrupted I/O, release order and signal-to-exit."""
    import csv
    import os
    import tempfile
    from pathlib import Path

    src = HISTORY / "host"
    index = b.object(b.emit("index", [], tool="pipelineC"), "vive")
    host = b.object(b.emit("host", [], tool="hostC"), "host", flags=["-I", src])
    adapter = b.object(src / "adapter.c", "adapter")
    b.link("vive-host", [host, adapter, index])
    sys.path.insert(0, str(HISTORY / "pipeline"))
    sys.path.insert(0, str(src))
    faults = history("host_faults", "host/faults.py")
    fifo = history("host_fifo", "host/fifo.py")
    with redirect_stdout(sys.stderr):
        faults.run(b.out, cc=b.cc)
    rows = list(csv.DictReader((b.out / "faults.tsv").open(), delimiter="\t"))
    for mode in ("fifo_input_alone", "fifo_output_alone", "fifo_output_ready", "fifo_output_full",
                 "fifo_input_term", "fifo_output_term"):
        with tempfile.TemporaryDirectory(dir=b.out) as tmp:
            observations = fifo.exercise(b.out, Path(tmp), mode, False)
        names = ("case", "exit", "signal", "open_flags", "open_error", "wait_channel",
                 "ms_before_peer", "id_receipts", "held_at_exit", "io_receipts")
        rows.append(dict(zip(names, observations, strict=True)))
    # The old host receiver waits for the live worker team before delivering the
    # real signal. Preserve its exit-code and previous-output oracle.
    host_run = history("host_signals", "host/run.py")
    with redirect_stdout(sys.stderr):
        host_run.pipeline.corpus(b.out, job_count=32, widths=(1, 7, 23, 79, 251))
    cpus = sorted(os.sched_getaffinity(0))[:2]
    if len(cpus) != 2:
        raise ValueError("host signal latency requires two available Linux CPUs")
    host_run.interrupt(b.out, cpus)
    rows.extend(csv.DictReader((b.out / "signals.tsv").open(), delimiter="\t"))
    return rows
