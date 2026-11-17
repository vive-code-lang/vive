"""Compare ADTS muxer output, first-PCE state, channel/length bounds and public AVIO failures."""
import argparse
import itertools
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avcodec_client import compile_client

INVALID = -int.from_bytes(b"INDA", "little")


def padded(bits):
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


def object_bits(value):
    return f"{value:05b}" if value < 31 else "11111" + f"{value - 32:06b}"


def rate_bits(value):
    return f"{value:04b}" + (f"{44100:024b}" if value == 15 else "")


def asc(obj=2, rate=3, layout=2, flags=0):
    return padded(object_bits(obj) + rate_bits(rate) + f"{layout:04b}{flags:03b}")


def pce(counts, mix, comment):
    front, side, back, lfe, associated, coupled = counts
    body = "1001010101" + "".join(f"{n:0{w}b}" for n, w in zip(counts, (4, 4, 4, 2, 3, 4)))
    body += "".join("0" if x is None else "1" + f"{x:0{w}b}" for x, w in zip(mix, (4, 4, 3)))
    for count, width in ((front + side + back, 5), (lfe + associated, 4), (coupled, 5)):
        body += "".join(f"{(i * 9 + 3) % (1 << width):0{width}b}" for i in range(count))
    rest = bytes([len(comment)]) + comment
    return padded(body) + rest, padded("101" + body) + rest


def scenario(config, packets, mpeg=0, direct=1, refuse=0, raw=0):
    lines = [f'I {config.hex() or "-"} {mpeg} {direct} {refuse} {raw}']
    for size, side, *failure in packets:
        lines.append(f'P {size} {side.hex() or "-"} {failure[0] if failure else 0}')
    return "\n".join([*lines, "T", ""]).encode()


def capture(exe, tape):
    proc = subprocess.run([exe], input=tape, capture_output=True, check=True)
    return proc.stdout, proc.stderr


def framed(transcript):
    return bytes.fromhex(transcript.splitlines()[-1].split(b" ", 4)[-1].decode())


def length(wire):
    return (wire[3] & 3) << 11 | wire[4] << 3 | wire[5] >> 5


def public(builds, out):
    clients = [compile_client(b, HERE / "client.c", out / ("client-" + str(i)), flags=("-std=c17",))
               for i, b in enumerate(builds)]
    observations = []

    def group(cases, pristine=True):
        tape = b"".join(cases)
        got = [capture(c, tape) for c in clients]
        match = got if pristine else got[1:]
        if any(o != match[0] for o in match):
            for case in cases:
                small = [capture(c, case) for c in (clients if pristine else clients[1:])]
                if any(o != small[0] for o in small):
                    raise AssertionError((case[:300], [v[0][:230] for v in small], [v[1][:130] for v in small]))
            raise ValueError("stateful mux transcript differs")
        observations.extend(cases)
        return got

    group([scenario(asc(o,r,c), [(3,b"")], mpeg=m) for o,r,c,m in
           itertools.product(range(1,5),range(15),range(1,8),range(2))])
    group([scenario(asc(o,4), [(3,b"")]) for o in (*range(31), *range(32,96))])
    group([scenario(asc(o,r,c,g), [(3,b"")]) for o,r,c,g in
           itertools.product(range(1,5),(4,15),(1,2,15),range(8))])
    group([scenario(padded(object_bits(outer)+rate_bits(rate)+"0010"+rate_bits(ext)+object_bits(base)+"0000000"),
                    [(3, b"")]) for outer,rate,ext,base in itertools.product((5,29),(3,15),(4,15),(2,3,22,36))])
    group([scenario(bytes([octet]), [(3,b"")]) for octet in (0,8,12,16,20,24,30,32,40,120,232,248)])
    pces = [pce(c,m,v) for c,m,v in itertools.product(((0,0,0,0,0,0),(1,2,3,1,0,2),(15,15,15,3,7,15)),
            ((None,None,None),(3,5,6),(None,11,0)),(b"",b"A\0B",bytes(range(255))))]
    for body, expected in pces:
        cfg = asc(layout=0) + body
        states = [scenario(cfg, [(0,b""),(3,b""),(9,b"")], raw=raw) for raw in (0,1)]
        states += [scenario(b"",[(0,cfg),(3,cfg),(3,asc(layout=1))],raw=raw) for raw in (0,1)]
        group(states)
        wire = framed(capture(clients[-1],states[0])[0])
        if wire[7:7+len(expected)] != expected or length(wire) != 10 + len(expected) or length(wire[length(wire):]) != 16:
            raise ValueError("pending PCE was lost, repeated, or misaligned")
    cfg = asc(layout=0) + pces[1][0]
    group([scenario(cfg, [(0,b""),(17,b""),(57,b""),(3,b"")], direct=d, refuse=n, raw=r)
           for d,n,r in itertools.product((0,1),range(1,9),(0,1))])
    group([scenario(b"",seq,raw=r) for seq,r in itertools.product((
          [(0,asc()),(2,b""),(3,asc()),(4,b"")], [(3,asc(7)),(1,asc()),(1,asc(layout=1))],
          [(1,asc()),(2,asc(7)),(1,b"")],[(8,b""),(7,b"")]),(0,1))])
    group([scenario(b"",[(5,cfg,1),(3,b""),(7,asc()),(4,b"")],raw=r,direct=d)
           for r,d in itertools.product((0,1),repeat=2)])
    # An invalid replacement after an allocation refusal must not overwrite the
    # previous valid header or attach an old PCE to a newly configured layout.
    group([scenario(b"",[(5,cfg,1),(3,asc(7)),(4,b"")],raw=1),
           scenario(b"",[(5,cfg,1),(3,asc(layout=1)),(4,b"")],raw=1)], pristine=False)
    group([scenario(asc(),[(n,b"")],raw=r) for n,r in itertools.product(
        (0,1,4095,8183,8184,8185,8192,16375,16376,16377,17000),(0,1))], pristine=False)
    group([scenario(asc(layout=c),[(1,b"")]) for c in range(8,15)], pristine=False)
    for corrected in clients[1:]:
        good, _ = capture(corrected, scenario(asc(),[(8184,b"")]))
        if length(framed(good)) != len(framed(good)) or len(framed(good)) != 8191:
            raise ValueError("maximum ADTS frame did not round trip through its size field")
        bad, _ = capture(corrected, scenario(asc(),[(8185,b"")],raw=1))
        if f"P {INVALID} ".encode() not in bad or framed(bad):
            raise ValueError("unrepresentable frame was emitted")
        layout, _ = capture(corrected, scenario(asc(layout=11),[(1,b"")],raw=1))
        if f"I {INVALID}".encode() not in layout or framed(layout):
            raise ValueError("unrepresentable channel layout was emitted")
    orig, _ = capture(clients[0], scenario(asc(),[(8185,b"")],raw=1))
    if len(framed(orig)) != 8192 or length(framed(orig)) != 0:
        raise ValueError("original frame overflow not reproduced")
    orig, _ = capture(clients[0], scenario(asc(layout=11),[(1,b"")],raw=1))
    wire = framed(orig)
    if ((wire[2] & 1) << 2 | wire[3] >> 6) != 3 or not (wire[2] & 2):
        raise ValueError("original layout spill not reproduced")
    print(f"{len(observations)} public mux contexts; first-PCE lifetime, AVIO failures, raw writes and corrected field limits match")


def media(builds, samples):
    for file in ("al05_44.mp4", "al22_chCfg0PCE_44.mp4", "al_sbr_cm_48_5.1.mp4", "ct_faac-adts.aac"):
        path = samples / "aac" / file
        outputs = []
        for b in builds:
            outputs.append(subprocess.check_output([b/"ffmpeg","-v","error","-i",path,"-map","0:a:0",
                "-c:a","copy","-bitexact","-f","adts","pipe:1"]))
        if not outputs[0] or any(x!=outputs[0] for x in outputs[1:]):
            raise ValueError(f"{file} ADTS bytes differ")
        decoded = [subprocess.run([b/"ffmpeg","-v","error","-f","aac","-i","pipe:0","-f","s16le","pipe:1"],
                                  input=wire, capture_output=True, check=True).stdout for b,wire in zip(builds,outputs)]
        if not any(decoded[0]) or any(x!=decoded[0] for x in decoded[1:]):
            raise ValueError(f"{file} decoded PCM differs")
        print(f"{file}: {len(outputs[0])} remuxed bytes, {len(decoded[0])} decoded PCM bytes")
    for mpeg,id3,ape in itertools.product((0,1),repeat=3):
        args=["-v","error","-i",samples/"aac/al05_44.mp4","-frames:a","2","-c:a","copy","-bitexact",
              "-metadata","title=Vive","-write_mpeg2",str(mpeg),"-write_id3v2",str(id3),"-write_apetag",str(ape),
              "-f","adts","pipe:1"]
        got=[subprocess.check_output([b/"ffmpeg",*args]) for b in builds]
        if got[0]!=got[1] or got[0]!=got[2] or got[0].startswith(b"ID3")!=bool(id3) or (b"APETAGEX" in got[0][-160:])!=bool(ape):
            raise ValueError("MPEG ID or metadata tags differ")
    print("eight MPEG ID, ID3v2 and APEv2 option combinations match")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","corrected_native","checked","samples"):
        cli.add_argument(name,type=Path)
    a=cli.parse_args()
    builds=[b.resolve() for b in (a.stock,a.corrected_native,a.checked)]
    for b,expected in zip(builds,(set(),set(),{"vive_adts_mux_init","vive_adts_mux_packet","vive_adts_mux_tags"})):
        symbols=subprocess.check_output(["nm","-u",b/"libavformat/adtsenc.o"],text=True).split()
        actual={s.lstrip("_") for s in symbols if s.lstrip("_").startswith("vive_adts_mux_")}
        if actual!=expected: raise ValueError((b,actual,expected))
    with tempfile.TemporaryDirectory() as tmp:
        public(builds,Path(tmp))
        media(builds, a.samples.resolve())
