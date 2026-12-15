"""GDB events for trace-worker.gdb during the duplicate-label CLI replay."""
import json
import os
from pathlib import Path
import time

import gdb

log = Path(os.environ["VIVE_KEY_TRACE"])
events = log.open("w", buffering=1)


def ready(event):
    log.with_suffix(".pid").write_text(str(event.inferior_thread.inferior.pid))
    gdb.events.new_thread.disconnect(ready)


def observe(event):
    if not isinstance(event, gdb.BreakpointEvent):
        return
    now = time.monotonic_ns()
    frame = gdb.newest_frame()
    short_id, alias = (int(frame.read_register(r)) % (1 << 64) for r in ("rdx", "rcx"))
    callers = []
    while frame:
        loc = frame.find_sal()
        if loc.symtab and "crates/" in loc.symtab.filename:
            path = loc.symtab.filename.rsplit("crates/", 1)[1]
            if path.startswith(("db/src/", "storage/src/")):
                callers.append(f"{path}:{loc.line}")
        frame = frame.older()
    print(json.dumps([now, short_id, alias, callers]), file=events)


def finish(event):
    print(json.dumps([event.exit_code, int(gdb.parse_and_eval("$vive_hits"))]), file=events)


gdb.events.new_thread.connect(ready)
gdb.events.stop.connect(observe)
gdb.events.exited.connect(finish)
