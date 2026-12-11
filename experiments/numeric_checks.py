"""Native trap and WebAssembly result checks for the numeric control."""
import json
import os
from pathlib import Path
import resource
import signal
import subprocess


def no_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def require_trap(status, case, stderr=""):
    if status not in (-signal.SIGILL, -signal.SIGTRAP):
        raise RuntimeError(f"{case} did not trap (exit status {status})\n{stderr}".rstrip())


def must_trap(fn, *args):
    pid = os.fork()
    if pid == 0:
        no_core()
        # A deliberate trap should terminate this child without a Python traceback.
        signal.signal(signal.SIGILL, signal.SIG_DFL)
        fn(*args)
        os._exit(0)
    _, status = os.waitpid(pid, 0)
    require_trap(os.waitstatus_to_exitcode(status), f"{fn.__name__}{args}")


def wasm_fixture(path, cases, exports=None):
    # Decimal strings retain i64 boundaries in JS. Wasm returns booleans as 0 or 1.
    fixture = dict(path=str(path), cases=[
        dict(entry=entry, args=[str(arg) for arg in args],
             expected=None if expected is None else str(int(expected)))
        for entry, args, expected in cases
    ])
    if exports is not None:
        fixture["exports"] = ["bl_fn_" + name for name in exports]
    return fixture


def check_wasm(out, fixtures, timeout=None):
    data = out / "wasm-fixtures.json"
    data.write_text(json.dumps(fixtures))
    checker = Path(__file__).with_name("wasm-check.mjs")
    subprocess.run(["node", checker, data], check=True, timeout=timeout)
