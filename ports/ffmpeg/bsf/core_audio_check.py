"""Compare registered DTS and E-AC-3 core extraction through AVBSF and real media."""
import argparse
import itertools
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

from adts_check import INVALID, padded, public_cases
import check

HERE = Path(__file__).resolve().parent


def enhanced(kind=0, n=32, sr=0, blocks=3, mode=2, ident=16, sub=0, channel=None, comp=()):
    # Dual mono has two volume control fields before the dependent channel map.
    fields = [(0x0b77, 16), (kind, 2), (sub, 3), (n // 2 - 1, 11), (sr, 2), (blocks, 2),
              (mode, 3), (0, 1), (ident, 5)]
    for i in range(1 if mode else 2):
        fields += [(27, 5), (i in comp, 1)]
        if i in comp:
            fields += [(197, 8)]
    if kind == 1:
        fields += [(channel is not None, 1)]
        if channel is not None:
            fields += [(channel, 16)]
    bits = "".join(format(int(v), f"0{w}b") for v, w in fields)
    return padded(bits).ljust(n, b"\0")


def vectors(codec):
    lines, expected = ["I -"], ["I 0"]
    def packet(wire, offset=0, used=None, bad=False):
        # Preserve an unrelated pre-existing side-data entry on every other packet.
        side = len(lines) % 2
        lines.append(f"P {wire.hex() or '-'} 0 {side}")
        if bad:
            expected.append(f"P {INVALID} - - -")
        else:
            out = wire[offset:] if used is None else wire[offset:offset + used]
            expected.append(f"P 0 {offset} {out.hex() or '-'} {'5a' if side else '-'}")
    if codec == "dca_core":
        for marker, size, n in itertools.product((0x7ffe8001, 0xfe7f0180, 0x1fffe800, 0xff1f00e8, 0x64582025),
                                                (1, 7, 8, 16, 33, 16384), range(35)):
            frame = (marker.to_bytes(4, "big") + bytes([79]) +
                     (((size - 1) << 4) | 13).to_bytes(3, "big") + bytes(range(35)))[:n]
            used = len(frame)
            if marker == 0x7ffe8001 and n >= 4:
                core = 1 if n < 8 else size
                if core <= n: used = core
            packet(frame, used=used)
    else:
        rates = (32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384, 448, 512, 576, 640)
        for sr, code in itertools.product(range(4), range(64)):
            wire = b"\x0b\x77\x00\x00" + bytes([(sr << 6) | code, 8 << 3]) + bytes(4)
            if sr == 3 or code >= 38:
                packet(wire, bad=True)
            else:
                rate = rates[code // 2]
                total = 2 * (rate * 2, rate * 320 // 147 + (code & 1), rate * 3)[sr]
                packet(wire)
                packet(wire.ljust(total + 5, b"\0"), used=total)
        for kind, sr, blocks, mode, comp in itertools.product(range(4), range(4), range(4),
                                                             (0, 2, 7), ((), (0,), (0, 1))):
            wire = enhanced(kind, sr=sr, blocks=blocks, mode=mode, comp=comp,
                            channel=0x0400 if kind == 1 else None)
            if kind == 3 or (sr, blocks) == (3, 3):
                packet(wire, bad=True)
            elif kind == 1:
                packet(wire, used=0)
                packet(wire + enhanced(0) + b"tail", offset=32)
                packet(wire + enhanced(2), offset=32)
                packet(wire + enhanced(1), used=0)
                packet(wire + b"bad", bad=True)
            else:
                packet(wire + b"extension", used=32)
        for ident, sub in itertools.product(range(11, 32), range(8)):
            packet(enhanced(0, ident=ident, sub=sub), bad=ident > 16 or sub != 0)
        for physical in range(10):
            part = enhanced(0)[:physical]
            # At five bytes the zero-padded bitstream ID selects legacy AC-3,
            # for which byte 4's low six bits (52) are an invalid size code.
            packet(part, bad=physical < 2 or physical == 5)
        packet(bytes(16), bad=True)
    lines.extend(("E", "F")); expected.extend(("E", "F"))
    return lines, expected


def commands(stock, checked, reference, work):
    pcm = b"".join(((i * 97) % 27001 - 13700).to_bytes(2, "little", signed=True) for i in range(60000))
    cases = []
    for fmt, enc, bsf in (("dts", "dca", "dca_core"), ("eac3", "eac3", "eac3_core")):
        wire = check.output(reference, "-v", "error", "-f", "s16le", "-ar", "48000", "-ac", "2",
                            "-i", "pipe:0", "-c:a", enc, "-strict", "-2", "-b:a", "768k", "-f", fmt, "pipe:1", data=pcm)
        streams = [("independent", wire, wire)]
        if fmt == "eac3":
            augmented = (HERE / "fixtures/eac3-dependent.eac3").read_bytes()
            independent = bytearray()
            pos = 0
            roles = []
            while pos < len(augmented):
                assert augmented[pos:pos + 2] == b"\x0b\x77"
                n = ((int.from_bytes(augmented[pos + 2:pos + 4], "big") & 0x7ff) + 1) * 2
                role = augmented[pos + 2] >> 6
                if role == 0:
                    independent.extend(augmented[pos:pos + n])
                roles.append(role)
                pos += n
            assert pos == len(augmented) and roles == [0, 1, 0, 1]
            for sample, channels in ((augmented, 4), (independent, 2)):
                decoded = check.output(reference, "-nostdin", "-v", "error", "-xerror", "-err_detect", "crccheck+explode",
                                       "-f", "eac3", "-i", "pipe:0", "-f", "s16le", "pipe:1", data=bytes(sample))
                assert len(decoded) == 3072 * channels * 2
            streams.append(("dependent extensions", augmented, bytes(independent)))
        for label, source, want in streams:
            path = work / f"input.{fmt}"
            path.write_bytes(source)
            for pipe in (False, True):
                args = ["-v", "error", "-xerror", "-f", fmt, "-i", "pipe:0" if pipe else path,
                        "-map", "0:a:0", "-c:a", "copy", "-bsf:a", bsf, "-fflags", "+bitexact", "-f", fmt, "pipe:1"]
                output = [check.output(build / "ffmpeg", *args, data=source if pipe else None) for build in (stock, checked)]
                assert output[0] == output[1] == want and want, (label, fmt, pipe, len(want), list(map(len, output)))
                cases.append({"filter": bsf, "stream": label, "input": "pipe" if pipe else "file",
                              "input_bytes": len(source), "core_bytes": len(output[0])})
    return cases


def main(args):
    stock, checked, core = args.stock.resolve(), args.checked.resolve(), args.core.resolve()
    cc = os.environ.get("CC", "cc")
    cases = {name: vectors(name) for name in ("dca_core", "eac3_core")}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        domains = []
        for arm, build in (("stock", stock), ("checked", checked), ("sanitized", checked)):
            d = work / arm
            d.mkdir()
            objects = check.checked_objects(checked, d, core / "runtime", cc) if arm == "sanitized" else ()
            public = check.client(build, d, fixture="audio_probe.c", instrumentation=objects)
            for name, (lines, expected) in cases.items():
                public_cases(public, lines, expected, name)
            domain = check.client(build, d, fixture="core_audio_domain.c", instrumentation=objects)
            domains.append(check.output(domain).decode().strip())
        assert domains == [domains[0]] * 3
        mutants = []
        imports = {}
        for name, sym, original, change, sample, offset, n in (
                ("dca_core", "bsf_dts_core", "add core field 1", "add core field 2",
                 b"\x7f\xfe\x80\x01\x00\x00\x01\x00" + bytes(range(24)), 0, 18),
                ("eac3_core", "bsf_eac3_core", "following: set at span", "following: set at 0",
                 enhanced(1) + enhanced(0), 0, 32)):
            imports[name] = {}
            for mode, build in (("stock", stock), ("checked", checked)):
                output = subprocess.check_output(["nm", "-u", build / "libavcodec/bsf" / (name + ".o")], text=True)
                symbols = [line.split()[-1].lstrip("_") for line in output.splitlines() if line.split()]
                actual = sorted(symbol for symbol in symbols if symbol.startswith(("ff_vive_", "vive_")))
                assert actual == (sorted(("ff_vive_bsf_run", "vive_bsf_filter_transform", "vive_" + sym))
                                  if mode == "checked" else [])
                if mode == "checked": assert "ff_ac3_parse_header" not in symbols
                imports[name][mode] = symbols
            d = work / sym
            d.mkdir()
            text = (HERE / "core_audio.vive").read_text().replace("../../../core/std", os.path.relpath(HERE.parents[2] / "core/std", d))
            assert text.count(original) == 1
            src, c, obj = d / "core.vive", d / "core.c", d / "core.o"
            src.write_text(text.replace(original, change))
            with c.open("w") as file:
                subprocess.run([core / ".lake/build/bin/nativeC", "export", src, sym, "vive_" + sym], stdout=file, check=True)
            subprocess.run([cc, "-O3", "-std=c11", "-I", core / "runtime", "-c", c, "-o", obj], check=True)
            altered = check.client(checked, d, fixture="audio_probe.c", replacements=[obj])
            public_cases(altered, ["I -", f"P {sample.hex()} 0 0"], ["I 0", f"P 0 {offset} {sample[offset:offset+n].hex()} -"], name)
            mutants.append({"filter": name, "replacement": change, "output_bytes": n, "offset": offset})
        result = {"ffmpeg": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1", "compiler": args.revision,
                  "platform": platform.platform(), "arms": ["stock", "checked", "ASan+UBSan"],
                  "domains_per_arm": domains[0], "packet_cases_per_arm": {n: sum(x.startswith("P ") for x in l) for n, (l, _) in cases.items()},
                  "source_only_mutations": mutants, "registered_imports": imports,
                  "media": commands(stock, checked, args.reference.resolve(), work)}
        args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(domains[0], "and", len(result["media"]), "complete commands matched.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "core", "reference", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--revision", required=True)
    main(p.parse_args())
