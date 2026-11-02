"""Observe the marked retain operation on a fully populated ordered map or set."""
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re
import subprocess


@dataclass(frozen=True)
class Shape:
    count: int
    mask: int
    insertion: int
    is_set: bool

    @property
    def mark(self):
        return "set_work" if self.is_set else "map_work"

    def arguments(self):
        return [str(self.count), str(self.mask), str(self.insertion), str(int(self.is_set)), "1"]


SHAPES = {
    kind + "-" + name: Shape(count, mask, insertion, kind == "set")
    for kind in ("map", "set")
    for name, count, mask, insertion in (
        ("empty", 0, 85, 0), ("short", 16, 85, 2), ("keep", 65536, 255, 0),
        ("remove", 65536, 0, 0), ("half", 65536, 85, 0),
        ("sparse-removal", 4096, 254, 2), ("alternating-insertion", 16384, 85, 2),
    )
}


@cache
def digest(shape):
    result = 0
    word_mask = 2 ** 64 - 1
    for survivors in (False, True):
        if survivors:
            result ^= shape.count
        for rank in range(1, shape.count + 1):
            if bool(shape.mask & (1 << (rank & 7))) == survivors:
                result = ((result * 33) ^ rank) & word_mask
                if not shape.is_set:
                    result = ((result * 33) ^ (4 * rank + 255)) & word_mask
    return result


def event_totals(raw):
    labels = next(line.split()[1:] for line in raw if line.startswith("events:"))
    values = next(line.split()[1:] for line in raw if line.startswith("totals:"))
    return dict(zip(labels, map(int, values)))


def instruction_sites(executable, raw, symbol):
    assembly = subprocess.check_output(
        ["objdump", "-d", "-M", "intel", "--no-show-raw-insn", "--disassemble=" + symbol, executable], text=True)
    code = {int(pc, 16): insn for pc, insn in re.findall(r"^\s*([0-9a-f]+):\s+(\S.*)$", assembly, re.M)}
    functions = {}
    current = ""
    address = 0
    edge = False
    rows = []
    for line in raw:
        definition = re.match(r"^c?fn=\((\d+)\)(?: (.*))?$", line)
        if definition:
            identifier, name = definition.groups()
            if name:
                functions[identifier] = name
            if line.startswith("fn="):
                current = functions.get(identifier)
                edge = False
            continue
        if current != symbol:
            continue
        if line.startswith(("calls=", "jump=", "jcnd=")):
            edge = True
            continue
        if not line or line[0] not in "0123456789+-*":
            continue
        fields = line.split()
        position = fields[0]
        if position[0] in "+-":
            address += int(position, 0)
        elif position != "*":
            address = int(position, 0)
        if not edge and address in code and len(fields) > 2:
            values = [int(v) for v in fields[2:5]] + [0, 0]
            ir, reads, writes = values[:3]
            if ir:
                rows.append({"address": hex(address), "instructions": ir, "data_reads": reads,
                             "data_writes": writes, "instruction": code[address]})
        edge = False
    return sorted(rows, key=lambda row: (-row["instructions"], int(row["address"], 16)))


def observe(executable, shape, output, *, profile=False, check_only=False, sites=False):
    command = [str(executable), *shape.arguments()]
    if not check_only:
        output.parent.mkdir(parents=True, exist_ok=True)
        flags = ["--branch-sim=yes", "--cache-sim=yes", "--dump-instr=yes", "--collect-jumps=yes"] if profile else []
        command = ["valgrind", "--tool=callgrind", "--collect-atstart=no", "--toggle-collect=" + shape.mark,
                   *flags, "--callgrind-out-file=" + str(output), *command]
    proc = subprocess.run(command, capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(f"{executable}: {proc.stderr}")
    actual, _clock = map(int, proc.stdout.split())
    if actual != digest(shape):
        raise ValueError(f"{executable}: full retained/removal digest {actual}, expected {digest(shape)}")
    result = {"count": shape.count, "mask": shape.mask, "insertion": shape.insertion,
              "mark": shape.mark, "digest": actual}
    if not check_only:
        raw = output.read_text().splitlines()
        result["events"] = event_totals(raw)
        if sites:
            result["instruction_sites"] = instruction_sites(executable, raw, shape.mark)
    return result
