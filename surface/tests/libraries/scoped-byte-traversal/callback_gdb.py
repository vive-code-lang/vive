"""GDB's Python interpreter runs this file against the unchanged debug executable."""
import json
import os
import gdb

cases = []
word = gdb.lookup_type("uint64_t").pointer()


def value(name):
    return gdb.selected_frame().read_var(name)


def byte_at(address):
    return bytes(gdb.selected_inferior().read_memory(address, 1))[0]


class Root(gdb.Breakpoint):
    def stop(self):
        cases.append({"base": int(value("p0")), "size": int(value("n0")), "visits": []})
        return False


class Returned(gdb.FinishBreakpoint):
    def __init__(self, row, address, outputs):
        super().__init__(gdb.selected_frame(), internal=True)
        self.row, self.address, self.outputs = row, address, outputs

    def stop(self):
        self.row["returned"] = bool(self.return_value)
        self.row["words"] = [int(gdb.Value(p).cast(word).dereference()) for p in self.outputs]
        self.row["byte_after"] = byte_at(self.address)
        return False


class Visit(gdb.Breakpoint):
    def stop(self):
        case = cases[-1]
        cell = value("a0")
        address = int(cell["data"])
        row = {"logical": int(value("a1")), "offset": address - case["base"],
               "length": int(cell["len"]), "byte_before": byte_at(address)}
        case["visits"].append(row)
        Returned(row, address, (int(value("a4")), int(value("a5"))))
        return False


Root("vive_traversal", internal=True)
Visit(os.environ["VIVE_TRACE_VISITOR"], internal=True)
gdb.execute("set pagination off")
gdb.execute("set disable-randomization off")
gdb.execute("run")
if int(gdb.parse_and_eval("$_exitcode")) != 0:
    raise gdb.GdbError("the frozen native client failed")
for case in cases:
    del case["base"]
with open(os.environ["VIVE_TRACE_REPORT"], "w") as output:
    json.dump(cases, output)
