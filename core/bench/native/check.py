"""Compare ordinary .vive programs compiled to C with the raw machine and independent oracles."""

import ctypes
import json
import os
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / "bench/native"
RUNTIME = ROOT / "runtime"
EXAMPLES = ROOT / "examples"
DEFRA = EXAMPLES / "defradb"


def run(command, timeout=None):
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{command} failed\n{result.stderr}\n{result.stdout}")
    return result.stdout


def graph_answer():
    nodes = {1: (7, 4), 2: (13, 3), 3: (11, 4), 4: (5, 2), 5: (97, 0)}
    marked = set()
    cursor = 1
    digest = 0
    while cursor and cursor not in marked:
        marked.add(cursor)
        value, cursor = nodes[cursor]
        digest = (3 * digest + value) % (1 << 64)
    return {2: digest, 3: len(marked)}


def tree_answer():
    nodes = {1: (2, 3, 10), 2: (4, 0, 20), 3: (4, 0, 30), 4: (0, 1, 40)}
    visited = set()

    def visit(key):
        if not key or key in visited:
            return 0
        visited.add(key)
        left, right, value = nodes[key]
        return (value + 7 * visit(left) + 11 * visit(right)) % (1 << 64)

    digest = visit(1)
    return {2: digest, 3: len(visited)}


def callback_answer(right):
    state = 23 if right else 11
    results = []
    for argument in (5, 3):
        state = (state if right else 2 * state) + argument
        results.append(state)
    return dict(zip((2, 3), results))


@dataclass(frozen=True)
class Case:
    source: Path
    args: tuple[str, ...]
    status: str
    words: dict[int, int]
    issued: dict[int, int]
    banks: tuple[int, ...] | None = None
    libraries: dict | None = None


def cases():
    chain = EXAMPLES / "chain.vive"
    tree = HERE / "tree.vive"
    cb = HERE / "callback.vive"
    reuse = HERE / "reuse.vive"
    handoff = EXAMPLES / "handoff.vive"
    dispatch = EXAMPLES / "dispatch.vive"
    move = HERE / "move.vive"
    fail_alloc = ("--allocation-fails",)
    alternate = ("--branch-false",)
    return [
        Case(EXAMPLES / "split-view.vive", (), "ok", {1: 11}, {0: 1}),
        Case(HERE / "views.vive", (), "ok", {2: 5, 3: 7, 4: 42, 5: 1}, {0: 1}),
        Case(HERE / "views.vive", alternate, "ok", {2: 100, 3: 101, 4: 255, 5: 0}, {0: 1}),
        Case(HERE / "views.vive", fail_alloc, "err", {}, {}),
        Case(HERE / "view-extent.vive", (), "ok", {1: 123}, {0: 1}),
        Case(chain, (), "ok", graph_answer(), {0: 1}),
        Case(chain, fail_alloc, "err", {}, {}),
        Case(tree, (), "ok", tree_answer(), {0: 1}),
        # A malformed right child arrives while three callers have live scalar saves.
        Case(tree, alternate, "err", {}, {0: 1}),
        Case(tree, fail_alloc, "err", {}, {}),
        Case(cb, (), "ok", callback_answer(False), {0: 1}),
        Case(cb, alternate, "ok", callback_answer(True), {0: 1}),
        Case(cb, fail_alloc, "err", {}, {}),
        Case(dispatch, (), "ok", {2: 7}, {0: 1}),
        Case(dispatch, alternate, "ok", {2: 11}, {0: 1}),
        Case(EXAMPLES / "dispatch-miss.vive", (), "err", {}, {0: 1}),
        Case(reuse, (), "ok", {2: 41, 3: 99}, {0: 2}),
        Case(reuse, ("--deny", "0", "1"), "err", {}, {0: 1}),
        Case(move, (), "ok", {2: 37, 3: 9, 4: 14}, {0: 1, 1: 2}, (1, 0, 2, 3, 4)),
        Case(move, ("--deny", "1", "1"), "err", {}, {0: 1, 1: 1}, (1, 0, 2, 3, 4)),
        Case(handoff, (), "ok", {}, {0: 1, 1: 1}),
        Case(handoff, ("--deny", "1", "0"), "err", {}, {0: 1}),
        Case(handoff, fail_alloc, "err", {}, {}),
        Case(HERE / "idle-failure.vive", (), "ok", {0: 15, 1: 25}, {}),
        Case(HERE / "allocation-limit.vive", (), "ok", {1: 23}, {0: 1}),
    ]


def library_cases():
    channel = {"sent": [], "received": [], "discarded": []}
    delivered = {"sent": [713], "received": [713], "discarded": []}
    applied = {"applied": 1, "receipts": [{"id": 17, "action": "finish"}]}
    aborted = {"applied": 0, "receipts": [{"id": 17, "action": "abort"}]}
    txn = HERE / "transaction.vive"
    defra_txn = DEFRA / "transaction.vive"
    pending_cancel = DEFRA / "transaction-pending-cancel.vive"
    relay = EXAMPLES / "relay.vive"
    service = EXAMPLES / "service.vive"
    vector_channel = HERE / "vector-channel.vive"
    return [
        Case(HERE / "channel-query.vive", (), "ok", {}, {}),
        Case(HERE / "channel-status.vive", (), "ok", {0: 91}, {}, libraries={"channel": channel}),
        Case(HERE / "channel-discard.vive", (), "ok", {0: 20}, {}, libraries={
            "channel": {"sent": [19], "received": [], "discarded": [19]}}),
        Case(HERE / "channel-stream.vive", (), "ok", {0: 22, 1: 22}, {}, libraries={
            "channel": {"sent": [11, 22], "received": [11, 22], "discarded": []}}),
        Case(vector_channel, (), "ok", {}, {0: 1}, libraries={"channel": delivered, "transaction": applied}),
        Case(vector_channel, ("--allocation-fails",), "err", {}, {}, libraries={
            "channel": channel, "transaction": aborted}),
        Case(relay, (), "ok", {0: 713, 2: 713}, {1: 1}, libraries={"channel": delivered}),
        Case(relay, ("--channel-io-error",), "err", {0: 713, 2: 0}, {1: 1},
             libraries={"channel": channel}),
        Case(HERE / "publication.vive", (), "ok", {0: 7}, {}, libraries={"publication": 18446744073709551617}),
        Case(txn, (), "ok", {0: 0, 1: 0}, {}, libraries={"transaction": applied}),
        Case(txn, ("--lost-ack",), "ok", {0: 1, 1: 0}, {}, libraries={"transaction": applied}),
        Case(txn, ("--undelivered",), "err", {0: 1, 1: 0}, {}, libraries={"transaction": aborted}),
        Case(txn, ("--lost-ack", "--cancel"), "ok", {0: 1, 1: 1}, {}, libraries={"transaction": applied}),
        Case(defra_txn, (), "ok", {}, {}, libraries={"transaction": applied}),
        Case(defra_txn, ("--lost-ack",), "ok", {}, {}, libraries={"transaction": applied}),
        Case(defra_txn, ("--undelivered",), "err", {}, {}, libraries={"transaction": aborted}),
        Case(defra_txn, ("--cancel",), "err", {}, {}, libraries={"transaction": aborted}),
        Case(pending_cancel, ("--lost-ack", "--cancel"), "err", {}, {}, libraries={"transaction": applied}),
        Case(pending_cancel, ("--undelivered", "--cancel"), "err", {}, {}, libraries={"transaction": aborted}),
        Case(service, (), "ok", {0: 713, 1: 713}, {2: 1}, libraries={
            "channel": delivered, "publication": 29, "transaction": applied}),
        Case(service, ("--lost-ack",), "ok", {0: 713, 1: 713}, {2: 1}, libraries={
            "channel": delivered, "publication": 29, "transaction": applied}),
        Case(service, ("--cancel",), "err", {0: 713, 1: 713}, {2: 1}, libraries={
            "channel": delivered, "publication": 29, "transaction": aborted}),
        Case(service, ("--allocation-fails",), "err", {0: 713, 1: 713}, {}, libraries={
            "channel": delivered, "publication": 29, "transaction": aborted}),
    ]


def verify(case, native, reference):
    if native != reference:
        raise AssertionError(f"{case}: native {native} disagrees with machine {reference}")
    assert native["status"] == case.status, case
    libraries = {k: v for k, v in native.items() if k not in {"status", "rows"}}
    assert libraries == (case.libraries or {}), (case, libraries)
    rows = native["rows"]
    for slot, expected in case.words.items():
        assert rows[slot]["word"] == expected, (case, slot, rows[slot], expected)
    assert tuple(row["bank"] for row in rows) == (case.banks or tuple(range(len(rows)))), case
    issued = {row["bank"]: row["next"] for row in rows if row["next"]}
    assert issued == case.issued, (case, issued)
    for slot, row in enumerate(rows):
        assert row["receipts"] == list(reversed(range(row["next"]))), (case, row)
        assert row["saved"] == [], (case, row)
        if case.status == "err":
            assert row["word"] == case.words.get(slot), (case, row)


def check_rejections(backend, work):
    missing = work / "missing-import.vive"
    missing.write_text((HERE / "channel-query.vive").read_text().removeprefix("import channel"))
    unowned = work / "unowned-end.vive"
    unowned.write_text("import channel\nproc main in - ok - err -\n  channel.close-tx\n  return ok\nend\n")
    live = work / "live-on-exit.vive"
    live.write_text("import transaction\nproc main in @txn:fresh ok @txn:fresh err @txn:fresh\n  return ok\nend\n")
    sources = [EXAMPLES / (name + ".vive") for name in (
        "double-release", "owner-result", "relay-overwrite", "service-retry")]
    diagnostics = {
        DEFRA / "transaction-retry.vive": ("main/uncertain: transaction.submit", "permissions"),
        DEFRA / "transaction-drop-pending.vive": ("main/uncertain: return err", "do not match this exit"),
    }
    sources.extend([missing, unowned, live, *diagnostics])
    for source in sources:
        result = subprocess.run([backend, source], cwd=ROOT, capture_output=True, text=True, timeout=10)
        assert result.returncode == 1 and not result.stdout, source
        for fragment in diagnostics.get(source, ()):
            assert fragment in result.stderr, (source, result.stderr)
    return len(sources)


def native_flags(observe):
    flags = ["-DVIVE_OBSERVE=1"] if observe else []
    return ["-O2", "-std=c11", "-pthread", *flags, f"-I{RUNTIME}"]


def compile_native(backend, compiler, source, exe, *link_args, observe=True, runtime=RUNTIME / "runtime.c"):
    c_file = exe.with_suffix(".c")
    mode = ["--observe"] if observe else []
    c_file.write_text(run([backend, *mode, source]))
    run([compiler, *native_flags(observe), c_file, runtime, *link_args, "-o", exe])


def check_thread_creation_failure(backend, compiler, work):
    helper = work / "helper.vive"
    helper.write_text("import channel\nproc close_end in @tx ok - err -\n"
                      "  channel.close-tx\n  return ok\nend\n")
    pure = work / "pure.vive"
    pure.write_text("import helper.vive\n" + (EXAMPLES / "handoff.vive").read_text())
    shim = (HERE / "pthread-create-failure.c", "-Wl,--wrap=pthread_create")
    pure_exe = work / "pure"
    compile_native(backend, compiler, pure, pure_exe, *shim)
    result = subprocess.run([pure_exe], cwd=ROOT, capture_output=True, text=True, timeout=10)
    assert (result.returncode, result.stderr) == (0, "pthread_create: EAGAIN\n"), result
    native = json.loads(result.stdout)
    reference = json.loads(run([backend, "reference", pure, "--observe"], timeout=10))
    verify(Case(pure, (), "ok", {}, {0: 1, 1: 1}), native, reference)

    for source in (DEFRA / "transaction.vive", HERE / "channel-status.vive", HERE / "idle-failure.vive"):
        exe = work / f"no-thread-{source.stem}"
        compile_native(backend, compiler, source, exe, *shim)
        result = subprocess.run([exe], cwd=ROOT, capture_output=True, text=True, timeout=10)
        assert (result.returncode, result.stderr) == (0, ""), (source, result)
        assert json.loads(result.stdout) == json.loads(run([backend, "reference", source, "--observe"], timeout=10))

    blocking_exe = work / "blocking"
    compile_native(backend, compiler, HERE / "channel-stream.vive", blocking_exe, *shim)
    result = subprocess.run([blocking_exe], cwd=ROOT, capture_output=True, text=True, timeout=10)
    assert (result.returncode, result.stderr) == (70, "pthread_create: EAGAIN\n"), result


def check_default_runtime(backend, compiler, work):
    shim = HERE / "trace-allocation-failure.c"
    stream = work / "production-channel"
    compile_native(backend, compiler, HERE / "channel-stream.vive", stream,
                   shim, "-Wl,--wrap=realloc", observe=False)
    assert run([stream], timeout=10) == ""

    service = work / "production-service"
    # The service allocates its buffer with calloc. Releasing it needs no receipt node.
    compile_native(backend, compiler, EXAMPLES / "service.vive", service,
                   shim, "-Wl,--wrap=malloc", observe=False)
    assert run([service], timeout=10) == ""
    result = subprocess.run([service, "--cancel"], cwd=ROOT, capture_output=True, text=True, timeout=10)
    assert (result.returncode, result.stdout) == (1, ""), (result.returncode, result.stdout, result.stderr)


def check_allocator_refusal(backend, compiler, work):
    source = work / "allocation-edges.c"
    source.write_text(run([backend, "export", HERE / "allocation-edges.vive", "probe", "vive_allocation_edges"]))
    host = work / "allocator-host.o"
    run([compiler, "-O2", "-std=c11", "-c", HERE / "allocation-edges.c", "-o", host])
    exe = work / "allocation-edges"
    run([compiler, "-O3", "-flto", "-std=c11", "-pthread", f"-I{RUNTIME}", source, RUNTIME / "runtime.c",
         host, "-Wl,--wrap=malloc", "-Wl,--wrap=calloc", "-Wl,--wrap=realloc", "-o", exe])
    run([exe])


def check_buffer_export(backend, compiler, work):
    source = HERE / "export-buffer.vive"
    run([backend.with_name("vive"), "check", source])
    symbol = "vive_bump_first"
    generated = work / "export-buffer.c"
    generated.write_text(run([backend, "export", source, "bump_first", symbol]))
    word = ctypes.c_uint64

    def load(name, *link_args):
        library = work / (name + ".so")
        run([compiler, "-O2", "-std=c11", "-fPIC", "-shared", "-pthread", f"-I{RUNTIME}",
             generated, RUNTIME / "runtime.c", *link_args, "-o", library])
        fn = getattr(ctypes.CDLL(library), symbol)
        fn.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
        fn.restype = ctypes.c_bool
        return fn

    initial = (2**63 + 7, 91)
    words = (word * len(initial))(*initial)

    def call(fn, data, length, expected):
        result = word(913)
        assert fn(data, length, ctypes.byref(result)) == (expected is not None)
        assert result.value == (913 if expected is None else expected)
        assert tuple(words) == initial

    bump = load("bump")
    call(bump, words, len(words), initial[0] + 1)
    call(bump, None, 0, None)
    call(bump, words, len(words), initial[0] + 1)
    denied = load("grow-denied", HERE / "trace-allocation-failure.c", "-Wl,--wrap=realloc")
    call(denied, words, len(words), None)

    for proc, diagnostic in [("extra_owner", "both exits"), ("missing_error_word", "both exits"),
                             ("calls_peer", "cannot call library operations")]:
        rejected = subprocess.run([backend, "export", source, proc, symbol],
                                  cwd=ROOT, capture_output=True, text=True, timeout=10)
        assert rejected.returncode == 1 and not rejected.stdout and diagnostic in rejected.stderr, (
            proc, rejected.returncode, rejected.stderr)


def check_replaced_import(backend, work):
    for tool, command, name, source in [
        (ROOT / ".lake/build/bin/vive", "run", "typed",
         "proc main in x?:word ok x err -\n set x 9\n return ok\nend\n"),
        (backend, "reference", "low-level", "proc main in - ok - err -\n return ok\nend\n"),
    ]:
        root = work / "client.vive"
        dependency = work / f"{name}.vive"
        root.write_text(f"import {dependency.name}\n")
        os.mkfifo(dependency)
        with subprocess.Popen([tool, command, root], stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            with dependency.open("w") as pipe:
                # Replace the import after the reader has opened the first version.
                replacement = work / "replacement.vive"
                replacement.write_text("invalid replacement\n")
                replacement.replace(dependency)
                pipe.write(source)
            _, stderr = child.communicate()
            assert child.returncode == 0, stderr


def main():
    run(["lake", "build", "nativeC", "vive"])
    backend = ROOT / ".lake/build/bin/nativeC"
    compiler = os.environ.get("CC") or shutil.which("clang", path=os.defpath) or "clang"
    corpus = cases() + library_cases()
    with tempfile.TemporaryDirectory(prefix="vive-native-") as tmp:
        work = Path(tmp)
        check_replaced_import(backend, work)
        rejected = check_rejections(backend, work)
        runtime_object = work / "observed-runtime.o"
        run([compiler, *native_flags(True), "-c", RUNTIME / "runtime.c", "-o", runtime_object])
        programs = {}
        for index, source in enumerate(sorted({case.source for case in corpus})):
            exe = work / f"{index}-{source.stem}"
            compile_native(backend, compiler, source, exe, runtime=runtime_object)
            programs[source] = exe
        for case in corpus:
            native = json.loads(run([programs[case.source], *case.args], timeout=10))
            reference = json.loads(run([backend, "reference", case.source, "--observe", *case.args], timeout=10))
            verify(case, native, reference)
        check_thread_creation_failure(backend, compiler, work)
        check_default_runtime(backend, compiler, work)
        check_allocator_refusal(backend, compiler, work)
        check_buffer_export(backend, compiler, work)
    print(f"{len(corpus)} native runs matched the raw machine, independent results and receipts; "
          f"{rejected} invalid sources were rejected.")
    print("Three idle-sibling programs made zero pthread_create calls; two live-sibling programs exercised EAGAIN.")
    print("Default builds sent twice with realloc denied and returned service status 0/1 on success/cancel with malloc denied.")
    print("The LTO export preserved successful allocation and both allocator refusal paths.")
    print("4 calls through the exported C ABI passed and 3 checked procedures were refused export.")


if __name__ == "__main__":
    main()
