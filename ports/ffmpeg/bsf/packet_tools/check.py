"""Exercise noise and showinfo through two public FFmpeg AVBSF clients."""
from dataclasses import astuple, dataclass, replace
from pathlib import Path
import argparse
import math
import re
import subprocess
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link

NOPTS = -(1 << 63)
MASK = (1 << 32) - 1


@dataclass(frozen=True)
class Packet:
    size: int = 31
    seed: int = 5
    step: int = 13
    share: int = 0     # 0 unique, 1 retained reference, 2 read-only buffer
    refuse: int = 0
    pts: int = NOPTS
    dts: int = NOPTS
    duration: int = 12
    pos: int = 9
    flags: int = 1
    stream: int = 2
    flush: int = 0

    def bytes(self):
        pattern = bytes((self.seed + self.step * i) & 255 for i in range(256))
        return (pattern * ((self.size + 255) // 256))[:self.size]


PACKETS = tuple(Packet(size, seed=17 * i, step=13 + i, share=i % 3,
                       pts=[NOPTS, NOPTS + 1, NOPTS + 1024, -7, 10, 15, 0][i],
                       dts=[NOPTS + 1, -4, 0, 5, 7, NOPTS, 9][i],
                       duration=i + 1, pos=i * 11 - 1, flags=1 if i % 2 else 4, stream=i % 3)
                for i, size in enumerate((0, 1, 12, 31, 263, 5553, 37)))


@dataclass(frozen=True)
class Case:
    name: str
    amount: str = "-"
    drop: str = "-"
    legacy: int = 0
    amount_result: object = None
    drop_result: object = 0
    packets: tuple = PACKETS
    bsf: str = "noise"
    wrapped: bool = False
    timebase: tuple = (1, 90000)
    error: str = ""


def cases():
    yield Case("default")
    yield Case("amount zero", "0", amount_result=0)
    yield Case("amount one", "1", amount_result=1)
    yield Case("amount negative fraction", "-0.25", amount_result=-.25)
    yield Case("amount negative infinity", "-1/0", amount_result=-math.inf)
    yield Case("amount positive fractions", "if(mod(n,2),3.75,0.75)",
               amount_result=lambda v: 3.75 if v["n"] % 2 else .75)
    yield Case("amount NaN", "0/0", amount_result=math.nan)
    yield Case("drop NaN", drop="0/0", drop_result=math.nan)
    yield Case("signed zeros", "-0.0", "-0.0", amount_result=-0., drop_result=-0.)
    yield Case("positive fractional drop", "2", "if(mod(n,2),0.25,0)",
               amount_result=2, drop_result=lambda v: .25 if v["n"] % 2 else 0)
    yield Case("positive infinite drop", drop="1/0", drop_result=math.inf)
    yield Case("negative fractional drop divisor", "2", "-3.75", amount_result=2, drop_result=-3.75)
    yield Case("largest defined negative drop divisor", drop="-2147483647.75", drop_result=-2147483647.75)
    yield Case("largest defined positive fractional amount", "2147483647.75", amount_result=2147483647.75)
    yield Case("legacy drop", legacy=3)
    yield Case("expression supersedes legacy", drop="0", legacy=1)
    yield Case("max signed amount", "2147483647", amount_result=2147483647)
    yield Case("old byte state", "mod(state,17)+1", amount_result=lambda v: v["state"] % 17 + 1)

    def fields(v):
        return 1 + (v["n"] + v["size"] + v["pos"] + 2*v["duration"] + v["key"] + 1) % 23
    expr = "1+mod(n+size+pos+duration+d+key+eq(tb,1/90000),23)"
    yield Case("index size position duration key timebase", expr, amount_result=fields)
    yield Case("zero timebase denominator", "1+eq(tb,0)", amount_result=2, timebase=(1, 0))

    starts = ("1+eq(pts,nopts)+2*eq(dts,nopts)+4*eq(startpts,nopts)+8*eq(startdts,nopts)"
              "+16*eq(pts,startpts)+32*eq(dts,startdts)")
    def timestamps(v):
        return (1 + (v["pts"] == NOPTS) + 2*(v["dts"] == NOPTS)
                + 4*(v["startpts"] == NOPTS) + 8*(v["startdts"] == NOPTS)
                + 16*(v["pts"] == v["startpts"]) + 32*(v["dts"] == v["startdts"]))
    yield Case("rounded NOPTS and first timestamps", starts, amount_result=timestamps)

    # The first packet's failed COW still consumes its index and first timestamp.
    recovery = (Packet(113, share=1, refuse=1, pts=19), Packet(8, share=1, pts=41),
                Packet(17, share=0, pts=52))
    yield Case("COW refusal then next packets", "1+mod(n+state+startpts,7)",
               amount_result=lambda v: 1 + (v["n"] + v["state"] + int(v["startpts"])) % 7,
               packets=recovery)
    yield Case("allocation disabled on passthrough", "0", amount_result=0, packets=recovery)
    flushed = (PACKETS[1], replace(PACKETS[4], flush=1), PACKETS[3])
    yield Case("flush retains index state and timestamps", starts, amount_result=timestamps, packets=flushed)
    yield Case("flush retains showinfo packet count", bsf="showinfo", packets=flushed)
    yield Case("allocation disabled on drop", drop="eq(n,0)", drop_result=lambda v: v["n"] == 0,
               packets=recovery)

    # Just below UINT32_MAX after the first packet. At the next byte, the
    # wrapped zero is divisible by 3 while the unwrapped 2**32 would not be.
    crossing = (Packet((1 << 24) - 1, seed=255, step=0), Packet(3, seed=255, step=0, share=1),
                Packet(19, seed=9, step=13, share=2))
    yield Case("32-bit byte-state wrap", "if(eq(n,0),0,if(eq(n,1),3,eq(state,512)))",
               amount_result=lambda v: 0 if v["n"] == 0 else 3 if v["n"] == 1 else v["state"] == 512,
               packets=crossing)
    yield Case("invalid amount", "bad_ident", error="invalid")
    yield Case("invalid drop", drop="bad_ident", error="invalid")
    yield Case("default wrapped frames", wrapped=True, error="wrapped")
    yield Case("wrapped spelling must be literal zero", "0.0", wrapped=True, error="wrapped")
    yield Case("wrapped literal zero", "0", amount_result=0, wrapped=True)
    yield Case("wrapped default with drop", drop="1", drop_result=1, wrapped=True)

    sizes = (0, 1, 7, 8, 9, 15, 16, 17, 183, 184, 185, 5551, 5552, 5553, 65521, 131077)
    packets = tuple(replace(PACKETS[i % len(PACKETS)], size=size, seed=i*19) for i, size in enumerate(sizes))
    yield Case("showinfo all checksums and timestamps", bsf="showinfo", packets=packets, timebase=(1001, 30000))
    yield Case("showinfo allocation-free shared packet", bsf="showinfo", packets=recovery)


def build(root, archive, work, name, cc):
    root = root.resolve()
    exe = work / (name + "-client")
    if (root / "ffprobe").is_file():
        # The registry pulls in every compiled BSF, including its external libraries.
        link = client_link(root)[1:]
        link[link.index("ffprobe_g")] = str(exe)
        if archive:
            link = [str(archive.resolve()) if arg == "-lvive_bsf_tools" else arg for arg in link]
    else:
        link = ["libavcodec/libavcodec.a", "libavutil/libavutil.a"]
        if archive:
            link.append(archive.resolve())
        link += ["-lm", "-pthread", "-o", exe]
    subprocess.run([cc, "-std=c11", "-O2", "-I.", "-Isrc", HERE / "client.c", *link],
                   cwd=root, check=True)
    return exe

def execute(program, case, work, label, *, check=True):
    stem = label + "-" + case.name.replace(" ", "-")
    payload = work / (stem + ".bin")
    cmd = [program, case.bsf, case.amount, case.drop, str(case.legacy), str(int(case.wrapped)),
           *map(str, case.timebase), payload]
    inputs = "".join(" ".join(map(str, astuple(p))) + "\n" for p in case.packets)
    result = subprocess.run(cmd, input=inputs.encode(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=work)
    (work / (stem + ".log")).write_bytes(result.stdout)
    if check and result.returncode:
        raise AssertionError(f"{case.name}: {label} exit {result.returncode}, see {stem}.log")
    return result.returncode, result.stdout, payload.read_bytes() if payload.exists() else b""


def trace_rows(trace, prefix):
    return [line[len(prefix):] for line in trace.decode().splitlines() if line.startswith(prefix)]


def result(spec, variables):
    return spec(variables) if callable(spec) else spec


def observe(case, trace, body):
    again, nomem, invalid, wrapped = map(int, trace_rows(trace, "errors ")[0].split())
    assert trace_rows(trace, "init ") == [str({"": 0, "invalid": invalid, "wrapped": wrapped}[case.error])], case.name
    if case.error:
        assert not body
        expected_log = "Wrapped AVFrame" if case.error == "wrapped" else "Error in parsing expr"
        assert expected_log.encode() in trace, case.name
        return

    received = [tuple(map(int, row.split())) for row in trace_rows(trace, "receive ")]
    outputs = iter(tuple(map(int, row.split())) for row in trace_rows(trace, "output "))
    amounts = iter(trace_rows(trace, "log[40] Stream #"))
    checksums = iter(trace_rows(trace, "log[32] n:"))
    assert len(received) == len(case.packets), case.name
    state = offset = 0
    first_pts = first_dts = float(NOPTS)
    for i, packet in enumerate(case.packets):
        data = packet.bytes()
        pts, dts = float(packet.pts), float(packet.dts)
        if first_pts == NOPTS:
            first_pts = pts
        if first_dts == NOPTS:
            first_dts = dts
        variables = dict(n=i, size=packet.size, pos=packet.pos, duration=packet.duration,
                         key=bool(packet.flags & 1), pts=pts, dts=dts,
                         startpts=first_pts, startdts=first_dts, state=state)
        amount = drop = 0
        if case.bsf == "noise":
            default = -1 if case.drop == "-" and not case.legacy else 0
            raw = result(case.amount_result, variables) if case.amount_result is not None else default
            amount = 0 if math.isnan(raw) else (state % 10001) + 1 if raw < 0 else int(raw)
            raw_drop = result(case.drop_result, variables)
            if case.drop != "-" and not math.isnan(raw_drop):
                drop = state % abs(int(raw_drop)) == 0 if raw_drop < 0 else bool(raw_drop)
            elif case.drop == "-" and case.legacy:
                drop = state % case.legacy == 0
            log = f"{packet.stream} packet {i} pts {packet.pts} - amount {amount} drop {int(drop)}"
            assert next(amounts) == log, (case.name, log)
        else:
            expected = f"adler32:0x{zlib.adler32(data, 0):08x}"
            line = next(checksums)
            pattern = (r"\s*(\d+) size:\s*(\d+) pts:(\S+) pt:(\S+) dts:(\S+) dt:(\S+)"
                       r" ds:(-?\d+) d:(\S+) (adler32:0x[0-9a-f]{8})")
            fields = re.fullmatch(pattern, line)
            assert fields, (case.name, line)
            n, size, ts, pt, ds, dt, duration, d, crc = fields.groups()
            assert (int(n), int(size), int(duration), crc) == (i, packet.size, packet.duration, expected)
            for value, stamp, time in ((packet.pts, ts, pt), (packet.dts, ds, dt)):
                assert stamp == ("NOPTS" if value == NOPTS else str(value)), (case.name, line)
                if value == NOPTS:
                    assert time == "NOPTS"
                else:
                    assert math.isclose(float(time), value * case.timebase[0] / case.timebase[1],
                                        rel_tol=2e-6, abs_tol=1e-6), (case.name, line)
            assert math.isclose(float(d), packet.duration * case.timebase[0] / case.timebase[1],
                                rel_tol=2e-6, abs_tol=1e-6)
        failed_copy = bool(amount and packet.share and packet.refuse and not drop)
        status = again if drop else nomem if failed_copy else 0
        assert received[i] == (i, status), (case.name, i, received[i], status)
        if drop:
            state = (state + 1) & MASK
            continue
        if failed_copy:
            continue
        same = not (packet.share and amount)
        props = (i, int(same), (3 + i % 5) if same else 0, 2 if same and packet.share == 1 else 1)
        assert next(outputs) == props, (case.name, i, props)
        if amount:
            changed = bytearray(data)
            for j, byte in enumerate(data):
                state = (state + byte + 1) & MASK
                if state % amount == 0:
                    changed[j] = state & 255
            data = changed
        else:
            state = (state + sum(data) + len(data)) & MASK
        assert body[offset:offset + packet.size] == data, (case.name, i)
        offset += packet.size
    assert next(outputs, None) is None and next(amounts, None) is None and next(checksums, None) is None
    assert offset == len(body)
    if case.legacy and case.drop != "-":
        assert b"Ignoring dropamount." in trace


def undefined(programs, work):
    # C casts outside the int range, negation of INT_MIN and modulo zero have
    # no portable result. Record each subprocess and its output separately.
    probes = [("fractional-negative-drop", "0", "-0.5"), ("int-min-drop", "0", "-2147483648"),
              ("negative-infinite-drop", "0", "-1/0"), ("out-of-range-amount", "2147483648", "-"),
              ("positive-infinite-amount", "1/0", "-")]
    for name, amount, drop in probes:
        case = Case("native-undefined-" + name, amount, drop, packets=(Packet(9), Packet(8, share=1)))
        rows = []
        for label, exe in programs:
            code, log, _ = execute(exe, case, work, label, check=False)
            observations = trace_rows(log, "receive ")
            decisions = trace_rows(log, "log[40] Stream #")
            rows.append(f"{label} exit={code} receive={observations} decision={decisions}")
        print(f"{name} | " + " | ".join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="scratch directory for clients, logs and output payloads")
    parser.add_argument("stock", type=Path, help="stock static FFmpeg build")
    parser.add_argument("--checked", type=Path, help="checked static FFmpeg build")
    parser.add_argument("--archive", type=Path, help="libvive_bsf_tools.a")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    programs = [("stock", build(args.stock, None, work, "stock", args.cc))]
    if args.checked:
        programs.append(("checked", build(args.checked, args.archive, work, "checked", args.cc)))
    selected = list(cases())
    for case in selected:
        traces = []
        for label, program in programs:
            _, trace, body = execute(program, case, work, label)
            observe(case, trace, body)
            traces.append((trace, body))
        if len(traces) > 1:
            assert traces[0] == traces[1], case.name
    print(f"{len(selected)} defined cases and {sum(len(c.packets) for c in selected if not c.error)} packets passed on " +
          " and ".join(label for label, _ in programs))
    undefined(programs, work)


if __name__ == "__main__":
    main()
