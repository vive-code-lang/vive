"""Measure physical allocation of the real 1 GiB AVI/OpenDML rollover and compare all logical bytes."""
import argparse
import errno
from contextlib import nullcontext
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import PORT, RECORD, options, products


def physical(path):
    s = path.stat()
    return {"logical_bytes": s.st_size, "allocated_bytes": s.st_blocks * 512}


def write_pair(check, actors, role, source, work):
    registered, checked = work / "registered-avix.avi", work / "checked-native-avix.avi"
    check.run([actors["oracle"], "sparse", source, registered])
    command = check.copy(actors[role], source, checked)
    command[-3:-3] = ["-metadata_header_padding", str(0x40000000 - 24000)]
    check.run(command)
    return registered, checked


def observations(registered, checked):
    return {"stock": physical(registered), "checked": physical(checked)}


def data_extents(fd, size):
    offset = 0
    while offset < size:
        try:
            start = os.lseek(fd, offset, os.SEEK_DATA)
        except OSError as error:
            if error.errno == errno.ENXIO:
                return
            raise
        offset = os.lseek(fd, start, os.SEEK_HOLE)
        yield start, min(offset, size)


def compare_logical(check, left, right, full=False):
    size = left.stat().st_size
    if size != right.stat().st_size:
        raise ValueError("AVI logical lengths differ")
    if not full and hasattr(os, "SEEK_DATA") and hasattr(os, "SEEK_HOLE"):
        with left.open("rb") as first, right.open("rb") as second:
            a, b = first.fileno(), second.fileno()
            try:
                ranges = sorted([*data_extents(a, size), *data_extents(b, size)])
            except OSError as error:
                if error.errno not in (errno.EINVAL, errno.ENOTSUP, errno.EOPNOTSUPP, errno.ENOSYS):
                    raise
            else:
                # Bytes outside this union are holes in both files and read as zero.
                # Compare overlapping data once, including data opposite a hole.
                compared = end = 0
                for start, stop in ranges:
                    offset = max(start, end)
                    while offset < stop:
                        count = min(1 << 20, stop - offset)
                        if os.pread(a, count, offset) != os.pread(b, count, offset):
                            raise ValueError(f"AVI data differs in the extent starting at {offset}")
                        offset += count
                        compared += count
                    end = max(end, stop)
                return {"method": "union of data extents", "logical_bytes": size, "read_bytes_per_file": compared}
    if not check.equal_files(left, right):
        raise ValueError("AVI logical content differs")
    return {"method": "complete byte stream", "logical_bytes": size, "read_bytes_per_file": size}


def new_output(check, actors, role, source, work, full):
    registered, checked = write_pair(check, actors, role, source, work)
    closed = time.monotonic_ns()
    at_close = observations(registered, checked)
    if registered.stat().st_size <= 1 << 30:
        raise ValueError("the registered AVI muxer did not roll over at 1 GiB")
    comparisons = {"new_names": compare_logical(check, registered, checked, full)}
    observed = (check.match_probe(actors["stock"], actors["standalone"], registered) if full
                else check.probe(actors["standalone"], registered))
    index = check.probe(actors["standalone"], registered, mode="--index")["index"]
    if index != {"segments": 2, "idx1_entries": 10, "masters": 2, "leaves": 4, "payload_bytes_read": 0}:
        raise ValueError(f"unexpected registered AVI index: {index}")
    result = {"input_bytes": source.stat().st_size, "at_close": at_close,
              "after_full_logical_comparison": observations(registered, checked),
              "all_logical_bytes_equal": True, "comparisons": comparisons,
              "packet_observer": "checked and independent stock FFprobe" if full else "checked probe",
              "index": index, "streams": observed["streams"], "packets": observed["packets"]}
    return result, closed


def rewrite_output(check, actors, role, source, work, result, closed, full, recreate):
    registered, checked = work / "registered-avix.avi", work / "checked-native-avix.avi"
    result["between_close_and_rewrite_ns"] = time.monotonic_ns() - closed
    states = ["rewrite_existing_names"]
    if recreate:
        states.append("unlink_and_recreate")
    for state in states:
        if state == "unlink_and_recreate":
            registered.unlink()
            checked.unlink()
        write_pair(check, actors, role, source, work)
        result[state] = observations(registered, checked)
        result["comparisons"][state] = compare_logical(check, registered, checked, full)


def historical(repo):
    def read(name):
        return json.loads(subprocess.check_output(["git", "-C", repo, "show", RECORD + ":" + PORT + "avi/" + name]))
    witness = read("macos-qualification.json")["seek"]["stock-opendml"]
    raw = read("macos-public.json")["filesystem_allocations_differ"]
    fields = {"stock": "allocated_bytes", "checked": "checked_allocated_bytes"}
    original = {role: {actor: raw["seek.stock-opendml." + field][role] for actor, field in fields.items()}
                for role in ("standalone", "public")}
    if any(original["standalone"][a] != witness[field] for a, field in fields.items()):
        raise ValueError("the original standalone and public comparison records disagree")
    return original, witness


def main():
    p = argparse.ArgumentParser(description=__doc__)
    options(p)
    p.add_argument("--rewrite", action="store_true", help="compare the same writer argv on new, rewritten and unlinked output names")
    p.add_argument("--full", action="store_true", help="also run both original complete seek/pipe/readback schedules")
    p.add_argument("--output", type=Path)
    p.add_argument("--work", type=Path, help="keep the input and sparse output files in a new work directory")
    args = p.parse_args()
    original, witness = historical(args.repo)
    check, actors = products(args)
    result = {"original": original, "original_witness": witness, "system": platform.system(),
              "machine": platform.machine(), "source": "original retained executables" if args.original_cache else "source reissued",
              "stock_control": "retained registered AVIO executable" if args.original_cache or args.stock_oracle else "source reissued registered AVIO executable",
              "observations": {}}
    if args.work:
        args.work.mkdir(parents=True)
    context = nullcontext(args.work) if args.work else tempfile.TemporaryDirectory(dir=args.cache.resolve())
    with context as temporary:
        source = check.media(actors["stock"], Path(temporary), "ffv1v3-pcm16", "ffv1")
        batches = (("standalone",), ("public",)) if args.full else (("standalone", "public"),)
        for batch in batches:
            ready = {}
            for role in batch:
                work = Path(temporary) / role
                work.mkdir()
                row, closed = new_output(check, actors, role, source, work, args.full)
                if row["at_close"]["stock"]["logical_bytes"] != witness["logical_bytes"] or len(row["packets"]) != witness["real_pipe_packets"]:
                    raise ValueError(f"{role} output does not reproduce the original file and packet counts")
                ready[role] = (work, row, closed)
            # On the measured APFS volume, rewriting after one second reproduced
            # the original high allocation. Both quick roles share the same wait.
            deadline = max(closed for _, _, closed in ready.values()) + 1_000_000_000
            time.sleep(max(0, (deadline - time.monotonic_ns()) / 1e9))
            for role, (work, row, closed) in ready.items():
                rewrite_output(check, actors, role, source, work, row, closed, args.full, args.full or args.rewrite)
                if args.full:
                    shutil.copyfile(source, work / source.name)
                    full = check.seeks(actors["stock"], actors["standalone"], actors[role], actors["oracle"], work)["stock-opendml"]
                    for name in ("index", "seeks", "logical_bytes", "checked_mux_all_logical_bytes_equal", "real_pipe_packets", "registered_large_junk_warning"):
                        if full[name] != witness[name]:
                            raise ValueError(f"{role} original full schedule diverged on {name}")
                    row["full_original_schedule"] = full
                result["observations"][role] = row
    if args.original_cache:
        result["retained_files_reopened"] = {}
        for role, name in (("standalone", "final-check"), ("public", "root-public")):
            path = args.original_cache / "avi-port" / name
            files = [path / "registered-avix.avi", path / "checked-native-avix.avi"]
            result["retained_files_reopened"][role] = {n: physical(f) for n, f in zip(("stock", "checked"), files)}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({r: {"new": v["at_close"], "rewritten": v["rewrite_existing_names"]}
                      for r, v in result["observations"].items()}))


if __name__ == "__main__":
    main()
