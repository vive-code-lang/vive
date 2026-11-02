"""Measure compiler export latency and native representation of the original ABI probes."""
import ctypes
import errno
import os
from pathlib import Path
import sys
import time

from common import HISTORY, ROOT, history


def footprint(b, study):
    std = ROOT / "core/std"
    data = HISTORY / "concurrency"
    channel = std / "owned_channel.vive"
    rows = []

    def compile_source(label, src):
        for level in ("-O3", "-Oz"):
            obj = b.object(src, label + level, flags=[level, "-ffunction-sections", "-fno-asynchronous-unwind-tables"])
            rows.append(dict(subject=label, opt=level, c_bytes=src.stat().st_size, **b.sizes(obj)))

    def export(label, source, proc, grants=()):
        start = time.perf_counter_ns()
        generated = b.export(label, source, proc, grants)
        elapsed = time.perf_counter_ns() - start
        compile_source(label, generated)
        for row in rows[-2:]:
            row["export_process_ns"] = elapsed
        return generated

    if study == "channels":
        src = data / "owned-channel/session.vive"
        for flavor, module in [("typed", std / "buffer_session.vive"),
                               ("erased", data / "owned-channel/erased_session.vive")]:
            source = b.out / (flavor + ".vive")
            source.write_text(src.read_text().replace("../../../std/buffer_session.vive",
                                                      os.path.relpath(module, b.out)))
            export("session_" + flavor, source, "protocol", [channel])
        sys.path.insert(0, str(data / "typed-wire"))
        erase = history("delegation_sizes", "concurrency/typed-wire/delegation_size.py").erase_phases
        for label, source in [("delegate_typed", data / "typed-wire/delegate_receiver.vive"),
                              ("delegate_erased", erase(b.out))]:
            export(label, source, "net", [channel])
        src = data / "owned-channel"
        for name, proc in [("join", "burst"), ("nested", "nested"), ("outcomes", "outcomes")]:
            export(proc, src / (name + ".vive"), proc, [channel] if name == "join" else [])
        # The provider-only data client observes the actual address crossing the queue.
        obj = b.object(data / "wire-choice/size-data.c", "wire-data")
        provider = b.object(b.core / "runtime/owned_channel.c", "provider")
        image = b.link("wire-data", [obj, provider])
        b.run([image])
        rows.append(dict(subject="word-channel-provider", **b.sizes(image)))
    elif study == "resources":
        examples = ROOT / "core/examples/resource"
        src = examples / "client.vive"
        export("transaction_resource", src, "query")
        (b.out / "transaction.vive").write_text((examples / "transaction.vive").read_text()
                                                .replace("\nresource ", "\nprivate record "))
        plain = b.out / "client.vive"
        plain.write_bytes(src.read_bytes())
        export("transaction_record", plain, "query")
        read = history("read_continuations", "resource/read-continuations/check.py")
        entry = read.prepare(b.out)
        generated = export("finish_probe", entry, "probe")
        # The original host includes the uninstrumented export and observes the
        # four continuation returns, the allocation count and refusal writeback.
        (b.out / "generated.c").write_bytes(generated.read_bytes())
        host = b.object(HISTORY / "resource/read-continuations/host.c", "read-host", flags=["-I", b.out])
        exe = b.link("read", [host])
        for g, target, ack in [(7, 7, 7), (7, 7, 8), (7, 8, 7), (2**64 - 1, 2**64 - 1, 2**64 - 1)]:
            for deny in [0, 1]:
                values = list(map(int, b.run([exe], input=f"{g} {target} {ack} {deny}\n").stdout.split()))
                fields = read.outcome(g, target, ack)
                expected = [0, 29, 29, 29, 29, 1, 0, 0] if deny else [1, *fields, 1, 1, fields[1]]
                if values != expected:
                    raise ValueError("wrong continuation or allocation effects")
                rows.append(dict(subject="continuation", generation=g, target=target, ack=ack,
                                 deny=bool(deny), observations=values))
    elif study == "foreign":
        examples = ROOT / "core/examples/resource"
        generated = export("read_jobs", examples / "read-jobs.vive", "read_jobs", [examples / "pending-read.vive"])
        control = HISTORY / "foreign/read-jobs-control.c"
        compile_source("c_read_jobs", control)
        sample = b.out / "bytes"
        sample.write_bytes(bytes([11, 23, 37, 49]))
        for arm, source in [("vive", generated), ("c", control)]:
            obj = b.object(source, arm + "-worker-client")
            exe = b.out / (arm + "-workers")
            b.run([b.rust, "--edition=2021", "-Cpanic=abort", "-Clink-arg=" + str(obj),
                   HISTORY / "foreign/workers.rs", "-o", exe])
            result = b.run([exe, sample], timeout=30)
            rows.append(dict(subject=arm + "-worker-effects", observations=result.stdout.splitlines()))
        for group, proc, modules in [
                ("task-observations", "empty_group", ["scope.vive"]),
                ("task-observations", "collection_order", ["scope.vive", "client.vive"]),
                ("linear-results", "pair", ["files.vive", "client.vive"]),
                ("linear-results", "rejected_spawn", ["files.vive"])]:
            folder = data / group
            export(proc, folder / "client.vive", proc, [folder / p for p in modules])
        cursor = data / "mobile-buffer/cursor.vive"
        export("dialog_roundtrip", data / "duplex-session/client.vive", "dialog_roundtrip", [channel, cursor])
        export("typed_wire", data / "typed-wire/client.vive", "typed_wire", [channel, cursor])
    return rows


def cleanup(b):
    src = HISTORY / "cleanup"
    unit = b.out / "cleanup.c"
    env = {**os.environ, "LEAN_PATH": str(b.core / ".lake/build/lib/lean")}
    unit.write_text(b.run([b.args.lean, "--run", b.core / "bench/cleanup/Main.lean"], env=env).stdout)
    driver = b.object(src / "driver.c", "driver")
    rows = []
    for arm, obj in [("vive", b.object(unit, "vive")), ("cpp", b.object(src / "guard.cpp", "cpp", cpp=True,
                                  flags=["-fno-exceptions", "-fno-rtti"])),
                     ("rust", b.rust_object(src / "guard.rs", "rust"))]:
        exe = b.link(arm, [obj, driver], cpp=arm == "cpp")
        obs = b.run([exe]).stdout.strip()
        rows.append(dict(implementation=arm, behavior=obs, **b.sizes(obj)))
    if len({r["behavior"] for r in rows}) != 1:
        raise ValueError("resource cleanup histories differ")
    return rows


def sparse(b):
    """Compare exact slot and owner histories before and after an overlapping move."""
    src = HISTORY / "sparse-run"
    (b.out / "unit.c").write_bytes(b.export("shift", src / "trace.vive", "shift_trace").read_bytes())
    obj = b.object(src / "native.c", "shift-host", flags=["-I", b.out])
    native = b.link("shift", [obj])
    rust = b.out / "stock"
    b.run([b.rust, "--edition=2021", "-O", src / "stock.rs", "-o", rust])
    rows = []
    for case in [(8, 0b00111100, 2, 6, 3), (8, 0b00111100, 2, 6, 1),
                 (8, 0b01111100, 2, 6, 3), (8, 0b00110100, 2, 6, 0),
                 (8, 0b00001111, 0, 4, 4), (8, 0b00111100, 2, 6, 2), (0, 0, 0, 0, 0)]:
        data = " ".join(map(str, case))
        expected = list(map(int, b.run([rust], input=data + "\n").stdout.split()))
        result, events = b.run([native], input=data + " -1\n").stdout.split("|")
        ok, status, attempts, *cells = map(int, result.split())
        if not ok or [status, *cells] != expected:
            raise ValueError(f"occupied-run move lost or rearranged owners incorrectly: {case}")
        rows.append(dict(capacity=case[0], mask=case[1], begin=case[2], end=case[3], destination=case[4],
                         accepted=bool(status & 1), allocation_attempts=attempts, cells=cells,
                         release_events=events.split()))
    return rows


def handoff_sizes(b):
    """The retained O3/Os, system/static four-arm ELF size matrix."""
    src = HISTORY / "concurrency/typed-wire"
    controls = history("handoff_profiles", "concurrency/typed-wire/cost/size.py")
    unit = b.export("delegate", src / "delegate_receiver.vive", "net", [ROOT / "core/std/owned_channel.vive"])
    rows = []
    for opt in ("speed", "size"):
        for profile, link, arm, image, text, libs in controls.build_profile(
                b.out, opt, unit, b.cc, b.cxx, b.rust, runtime=b.runtime):
            rows.append(dict(profile=profile, linkage=link, implementation=arm,
                             stripped_file_bytes=image, text_bytes=text, shared_libraries=libs))
    return rows


def descriptor_choices(b):
    """The original file and Unix-socket resource selection and allocator observer."""
    import re
    src = HISTORY / "resource/escaping-choice"
    replay = history("fd_choices", "resource/escaping-choice/check.py")
    unit = b.export("escape_two", src / "client.vive", "escape_two", [src / "handles.vive"])
    text = unit.read_text()
    carrier = re.search(r"typedef struct \{\s*vv_buffer f0;\s*vv_buffer f1;\s*\} (vv_type_\d+);", text)
    if carrier is None:
        raise ValueError("the choice layout changed; update the physical layout observer")
    (b.out / "generated.c").write_text(text)
    host = b.object(src / "host.c", "choice-host", flags=["-DCARRIER=" + carrier[1], "-I", b.out])
    provider = b.object(src / "provider.c", "provider")
    b.link("vive", [host, provider])
    replay.build_controls(b.out, b.cc, b.cxx, b.rust)
    return [dict(implementation=name, **replay.replay(b.out, name, name != "vive"))
            for name in ("vive", "cpp", "rust")]


def scalar_inputs(b):
    """Compile the original PCM, AIFF, WAVE and eight-f32 root requests."""
    ff = ROOT / "ports/ffmpeg"
    source = HISTORY / "scalar-inputs/inputs.vive"
    explicit = b.out / "explicit.vive"
    original = source.read_text()
    explicit.write_text(original.replace("  locals value:f32\n  fp.from_bits value bits ?\n"
                                         "  call twice value value out ?",
                                         "  locals value:f32 copy:f32\n  fp.from_bits value bits ?\n"
                                         "  fp.from_bits copy bits ?\n  call twice value copy out ?"))
    requests = [("pcm", ff / "pcm/format/packet.vive", "pcm_packet_size"),
                ("aiff", ff / "aiff/container.vive", "aiff_packet"),
                ("wave", ff / "probe/probe.vive", "probe_wave_stream"),
                ("f32x8", Path(__file__).parent / "f32x8/f32x8.vive", "swr_f32x8_common"),
                ("repeated", source, "float_bits"), ("explicit", explicit, "float_bits")]
    rows = []
    for name, path, proc in requests:
        start = time.perf_counter_ns()
        unit = b.export(name, path, proc)
        export_ns = time.perf_counter_ns() - start
        start = time.perf_counter_ns()
        obj = b.object(unit, name)
        clang_ns = time.perf_counter_ns() - start
        row = dict(subject=name, procedure=proc, export_process_ns=export_ns,
                   clang_process_ns=clang_ns, c_bytes=unit.stat().st_size, **b.sizes(obj))
        if name in ("repeated", "explicit"):
            library = b.out / (name + ".so")
            b.run([b.cc, "-shared", obj, "-o", library])
            call = getattr(ctypes.CDLL(str(library)), "vive_" + name)
            call.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
            call.restype = ctypes.c_bool
            for bits, expected in [(0, 0), (0x40000000, 0x40800000), (0x7f800000, 0x7f800000)]:
                out = ctypes.c_uint64()
                if not call(bits, ctypes.byref(out)) or out.value != expected:
                    raise ValueError(f"{name}: repeated f32 call changed its result bits")
            row["checked_f32_outputs"] = 3
        rows.append(row)
    return rows


def borrow(b):
    src = HISTORY / "borrow-results"
    expected = history("borrow_observer", "borrow-results/check.py").expected
    (b.out / "unit.c").write_bytes(b.export("projections", src / "project.vive", "projections").read_bytes())
    exe = b.link("projection", [b.object(src / "audit.c", "audit", flags=["-I", b.out])])
    rows = []
    for n, index, mode, denial in [(0,0,0,-1), (5,2,0,-1), (5,5,0,-1), (5,2,1,-1), (5,2,0,3)]:
        state, digest, attempts, *owners = b.run([exe], input=f"{n} {index} {mode} {denial}\n").stdout.split()
        ok, word, calls, count, fault = expected(n, index, mode, denial)
        releases = [tuple(map(int, item.split(","))) for item in owners]
        if (int(state), int(digest), int(attempts)) != (ok, word, calls) or sorted(releases) != [
                (i + 1, 16, i) for i in range(count)]:
            raise ValueError("borrowed projection changed ownership or allocated during observation")
        rows.append(dict(n=n, index=index, fault=fault, denial=denial,
                         allocation_attempts=calls, release_events=releases))
    source = HISTORY / "borrow-origins/choose.vive"
    unit = b.export("origin", source, "observe")
    rows.append(dict(subject="forwarded-multiple-origins", **b.sizes(b.object(unit, "origin"))))
    return rows


def foreign_buffers(b):
    """Observe borrowed addresses and a real worker transferring owned backing."""
    src = HISTORY / "foreign"
    rows = []
    for kind, name in [("readonly-view", "views"), ("writable-view", "writes")]:
        study = history(kind.replace("-", "_") + "_check", f"foreign/{kind}/check.py")
        source = src / kind / (name + ".vive")
        pairs = [arg for proc in study.ROOTS for arg in (proc, "vive_" + proc)]
        header = b.out / (name + ".h")
        header.write_text(b.run([b.bins / "nativeC", "export-local", b.entry(name, source), *pairs,
                                 "--trust-foreign-module", source]).stdout)
        clients = ("native", "capture") if kind == "readonly-view" else ("native",)
        for client in clients:
            obj = b.object(src / kind / (client + ".c"), name + "-" + client, flags=["-I", b.out])
            exe = b.link(name + "-" + client, [obj])
            rows.append(dict(subject=kind, client=client, observations=b.run([exe]).stdout.strip()))
    owned = src / "owned-buffer"
    model = history("owned_provider", "foreign/owned-buffer/check.py")
    unit = b.export("owned_provider", owned / "read.vive", "probe", [owned / "read.vive"])
    (b.out / "checked.c").write_bytes(unit.read_bytes())
    obj = b.object(owned / "host.c", "owned-host", flags=["-I", b.out])
    exe = b.link("owned", [obj])
    # Stale acknowledgement, short reads, read failure, generation retirement,
    # and failed backing allocation have different owner return obligations.
    cases = [(mode, 7, 0xfedcba9876543210, 17, 3, 0, 1, 1, 0) for mode in range(8)]
    cases.extend([(3, 2**64 - 1, 1, 8, 8, 1, 1, 0, 0), (4, 7, 23, 11, 8, 0, 1, 1, 1)])
    tape = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    for case, line in zip(cases, b.run([exe], input=tape).stdout.splitlines(), strict=True):
        fields = list(map(int, line.split()))
        if fields[7:-12] != model.expected(*case):
            raise ValueError("owned foreign read changed its result or allocation/settlement receipts")
        pid, tid, start, complete, joined, published = fields[-12:-6]
        worker_ran = bool(case[0] and not case[-1])
        expected_read = [-1, errno.EBADF] if case[5] else [case[4], 0]
        if worker_ran:
            if pid == tid or tid <= 0 or not (0 < start <= complete <= joined <= published):
                raise ValueError("worker read, join and publication happened out of order")
        elif [tid, start, complete, joined, published] != [0] * 5:
            raise ValueError("an unsubmitted read started a worker")
        if fields[-6:-4] != (expected_read if worker_ran else [0, 0]):
            raise ValueError("worker returned an unexpected POSIX read result")
        issued, submitted, worker, returned = fields[-4:]
        if case[-1]:
            preserved = issued == submitted == worker == returned == 0
        elif case[0]:
            preserved = issued != 0 and issued == submitted == worker == returned
        else:
            preserved = issued != 0 and submitted == worker == returned == 0
        if not preserved:
            raise ValueError("foreign transfer replaced or leaked the original owner")
        rows.append(dict(subject="owned-buffer", mode=case[0], generation=case[1], denied=bool(case[-1]),
                         output_and_effects=fields[7:-12], worker_ran=worker_ran, original_address_preserved=preserved))
    return rows
