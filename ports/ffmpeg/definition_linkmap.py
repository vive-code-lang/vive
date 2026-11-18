"""Resolve an Apple linker map against the sections of the existing executable."""
from pathlib import Path
import re
import struct
import subprocess


def sections(data):
    # Mach-O 64-bit little endian, as produced by Apple's x86_64 and arm64 linkers.
    if data[:4] != b"\xcf\xfa\xed\xfe":
        raise ValueError("expected a thin little-endian Mach-O 64 executable")
    offset = 32
    counts = struct.unpack_from("<I", data, 16)[0]
    result = {}
    for _ in range(counts):
        kind, size = struct.unpack_from("<II", data, offset)
        if kind == 0x19:  # LC_SEGMENT_64
            count = struct.unpack_from("<I", data, offset + 64)[0]
            for i in range(count):
                section, segment, address, length, file_offset, _, _, _, flags, *_ = struct.unpack_from(
                    "<16s16sQQIIIIIIII", data, offset + 72 + 80 * i)
                result[segment.rstrip(b"\0"), section.rstrip(b"\0")] = (address, length, file_offset, flags)
        offset += size
    return result


def member_name(label):
    match = re.fullmatch(r"(.+?)[\[(]([^\[\]()]+)[\])]", label)
    return (Path(match[1]), match[2]) if match else None


def relink(build, program, args, out):
    executable = out / program
    mapfile = out / (program + ".map")
    link = args.copy()
    link[link.index("-o") + 1] = str(executable)
    link.insert(1, "-Wl,-map," + str(mapfile))
    with (out / (program + ".link.log")).open("wb") as log:
        subprocess.run(link, cwd=build, stdout=log, stderr=subprocess.STDOUT, check=True)
    original, replay = (p.read_bytes() for p in (build / program, executable))
    old, new = sections(original), sections(replay)
    equal = old == new and all(original[start:start + size] == replay[start:start + size]
                               for _, size, start, _ in old.values() if start)
    report = {"link_exit": 0, "identical_file": original == replay, "sections": len(new),
              "identical_section_layout_and_contents": equal}
    if not equal:
        return {}, report
    # The ordinary symbol table lives in __LINKEDIT outside the sections checked
    # above. Verify each mapped entry against its address in the original file.
    addresses = {}
    raw = subprocess.check_output(["nm", "-P", "-g", build / program], text=True)
    for line in raw.splitlines():
        words = line.split()
        if len(words) >= 3 and words[1] == "T":
            addresses[words[0]] = int(words[2], 16)
    owners, symbols = {}, {}
    for line in mapfile.read_text(errors="surrogateescape").splitlines():
        if line.startswith("# Dead Stripped Symbols:"):
            break
        if match := re.fullmatch(r"\[\s*(\d+)\] (.+)", line):
            owners[match[1]] = member_name(match[2])
        elif match := re.fullmatch(r"(0x\w+)\s+0x\w+\s+\[\s*(\d+)\] (\S+)", line):
            address, index, name = match.groups()
            if owners.get(index) and addresses.get(name) == int(address, 16):
                archive, member = owners[index]
                symbols[name] = ((build / archive).resolve(), member)
    return symbols, report
