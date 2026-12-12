# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Record the private checked visitor's incoming values, not the worker's loop index."""
import json
import os

import gdb

base = None
foreground = None
visits = []


class Root(gdb.Breakpoint):
    def stop(self):
        global base, foreground
        base = int(gdb.selected_frame().read_var("p0"))
        foreground = gdb.selected_thread().global_num
        return False


class Visit(gdb.Breakpoint):
    def stop(self):
        if base is None:
            raise gdb.GdbError("visitor reached before the public root")
        frame = gdb.selected_frame()
        cell = frame.read_var("a0")
        child = gdb.selected_thread().global_num != foreground
        visits.append([int(cell["data"]) - base, int(cell["len"]), int(frame.read_var("a1")), child])
        return False


Root("vive_traverse", internal=True)
Visit(os.environ["VIVE_VISITOR"], internal=True)
gdb.execute("set pagination off")
gdb.execute("set print thread-events off")
gdb.execute("set disable-randomization off")
gdb.execute("run")
if base is None or int(gdb.parse_and_eval("$_exitcode")) != 0:
    raise gdb.GdbError("debug client failed")
with open(os.environ["VIVE_TAPE"], "w") as out:
    json.dump(visits, out)
