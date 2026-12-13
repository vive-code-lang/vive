# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare protocol phases with element-typed queues for the same receiver transfer."""
import argparse
import csv
from pathlib import Path
import subprocess

from delegation import CORE, SOURCE, emit, observe


def erase_phases(out):
    text = SOURCE.read_text()
    imports = next(line for line in text.splitlines() if line.startswith("import std.owned_channel "))
    text = text.replace(imports, "import std.owned_channel (BufferSender, BufferReceiver, buffer_channel, "
                                "buffer_sender_close, buffer_receiver_close, buffer_send, buffer_receive)")
    text = text.replace("WireSender<", "BufferSender<").replace("WireReceiver<", "BufferReceiver<")
    text = text.replace("wire_open<", "buffer_channel<").replace("wire_abort_sender<", "buffer_sender_close<")
    text = text.replace("wire_abort_receiver<", "buffer_receiver_close<")
    # The raw send and receive leave the original endpoint in its input slot.
    for before, after in [
        ("pub record Payload\npub record Grant\n", ""),
        ("type Words = WireStep<Payload,word,WireEnd>", "type Words = word"),
        ("type Courier = WireStep<Grant,BufferReceiver<Words>,WireEnd>", "type Courier = BufferReceiver<Words>"),
        ("courierDone:BufferSender<WireEnd> dataDone:BufferSender<WireEnd> ", ""),
        ("courierDone:BufferReceiver<WireEnd> ", ""),
        ("rxDone:BufferReceiver<WireEnd> ", ""),
        ("wire_send<Grant,BufferReceiver<Words>,WireEnd> courier batch wait courierDone", "buffer_send<Courier> courier batch wait"),
        ("wire_send<Payload,word,WireEnd> tx data wait dataDone", "buffer_send<Words> tx data wait"),
        ("close_tx<WireEnd> courierDone", "close_tx<Courier> courier"),
        ("close_tx<WireEnd> dataDone", "close_tx<Words> tx"),
        ("wire_receive<Grant,BufferReceiver<Words>,WireEnd> courier wait courierDone batch", "buffer_receive<Courier> courier batch wait"),
        ("close_rx<WireEnd> courierDone", "close_rx<Courier> courier"),
        ("wire_receive<Payload,word,WireEnd> rx wait rxDone data", "buffer_receive<Words> rx data wait"),
        ("close_rx<WireEnd> rxDone", "close_rx<Words> rx"),
    ]:
        text = text.replace(before, after, 1)
    path = out / "element.vive"
    path.write_text(text)
    return path


def text_size(file):
    sections = subprocess.check_output(["size", "-A", file], text=True)
    return sum(int(row.split()[1]) for row in sections.splitlines() if row.startswith(".text"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", action="append")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    caller = out / "main.c"
    caller.write_text("""#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
extern bool vive_delegate(uint64_t, uint64_t *);
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    uint64_t input = strtoull(argv[1], NULL, 10), output = 0;
    return !vive_delegate(input, &output) || input != output;
}
""")
    units = {}
    for name, source in [("protocol", SOURCE), ("element", erase_phases(out))]:
        units[name] = out / (name + ".c")
        emit(source, units[name])
    with (out / "sizes.tsv").open("w", newline="") as table:
        rows = csv.writer(table, delimiter="\t", lineterminator="\n")
        rows.writerow(("cc", "flags", "channel_type", "object_text", "linked_text", "stripped_file", "same_stripped_image"))
        for cc in args.cc or ["gcc", "clang-18"]:
            logs = []
            for name, unit in units.items():
                work = out / f"{Path(cc).name}-{name}"
                work.mkdir(exist_ok=True)
                observe(unit, work, cc)
                logs.append((work / "observations.log").read_bytes())
            assert logs[0] == logs[1]
            for opt in ("-O2", "-Os"):
                flags = [opt, "-std=c11", "-pthread", "-ffunction-sections", "-fdata-sections", "-I", CORE / "runtime"]
                products = []
                for name, unit in units.items():
                    base = out / f"{Path(cc).name}-{opt[1:]}-{name}"
                    obj, exe = base.with_suffix(".o"), base.with_suffix(".elf")
                    subprocess.run([cc, *flags, "-x", "c", "-c", "-", "-o", obj], input=unit.read_bytes(), check=True)
                    subprocess.run([cc, *flags, obj, CORE / "runtime/owned_channel.c", caller,
                                    "-Wl,--gc-sections,--build-id=none", "-s", "-o", exe], check=True)
                    for seed in (0, 17, 2**64 - 1):
                        subprocess.run([exe, str(seed)], check=True, timeout=10)
                    products.append((name, obj, exe))
                same = products[0][2].read_bytes() == products[1][2].read_bytes()
                for name, obj, exe in products:
                    rows.writerow((cc, opt, name, text_size(obj), text_size(exe), exe.stat().st_size, int(same)))


if __name__ == "__main__":
    main()
