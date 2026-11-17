"""Compare registered H.274 reconstruction, complete backing storage and decoder output with FFmpeg 8.1.1."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def frame_probe(stock, candidate):
    renamed = ("apply_film_grain", "hash_freep", "hash_init", "hash_verify")
    names = " ".join(f"-Dff_h274_{n}=ff_reference_h274_{n}" for n in renamed)
    # The reference stays in its own translation unit with the stock database.
    names = names.replace("ff_reference_h274_apply_film_grain", "ff_reference_h274_apply")
    with tempfile.TemporaryDirectory(prefix="vive-h274-") as td:
        tmp = Path(td)
        exe = tmp / "frames"
        mk = tmp / "probe.mk"
        ref = tmp / "pinned.c"
        source = stock / "src/libavcodec/h274.c"
        ref.write_text(f'''#include "{source}"
int ff_reference_h274_supported(int model, enum AVPixelFormat format);
int ff_reference_h274_supported(int model, enum AVPixelFormat format)
{{
    return ff_h274_film_grain_params_supported(model, format);
}}
''')
        mk.write_text(f"""{exe}: $(FF_DEP_LIBS)
\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "{HERE / 'grain_check.c'}" -o "{tmp / 'probe.o'}"
\t$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"{stock / 'src'}" -I"{stock / 'src/libavcodec'}" {names} -c "{ref}" -o "{tmp / 'reference.o'}"
\t$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "{tmp / 'probe.o'}" "{tmp / 'reference.o'}" $(FF_EXTRALIBS))
""")
        subprocess.run(["make", "-f", "Makefile", "-f", mk, exe], cwd=candidate, check=True)
        result = subprocess.check_output([exe], text=True).strip()
        print(result, flush=True)
        return result


def signed(value):
    coded = 2 * abs(value) - (value > 0) + 1
    return "0" * (coded.bit_length() - 1) + f"{coded:b}"


def packet(codec):
    # An explicit 8-bit model can be decoded before VVC activates its first
    # SPS. Each plane has one intensity interval and three model values.
    payload = "0001" + "0000000" + f"{2:08b}" * 3 + "00" + "0100" + "111"
    for scale, h, v in ((112, 6, 8), (96, 4, 5), (104, 7, 3)):
        payload += "00000000" + "010" + "00000000" + "11111111"
        payload += signed(scale) + signed(h) + signed(v)
    payload += "010" if codec == "h264" else "1"  # AVC repetition period or HEVC/VVC persistence
    if len(payload) % 8:
        payload += "1" + "0" * ((-len(payload) - 1) % 8)
    data = int(payload, 2).to_bytes(len(payload) // 8, "big")
    raw = bytes((19, len(data))) + data + b"\x80"
    # Annex B wraps the RBSP in a prefix SEI NAL with temporal_id_plus1=1.
    header = {"h264": b"\x06", "hevc": b"\x4e\x01", "vvc": b"\x00\xb9"}[codec]
    out = bytearray(b"\0\0\1" + header)
    zeros = 0
    for b in raw:
        if zeros == 2 and b <= 3:
            out.append(3)
            zeros = 0
        out.append(b)
        zeros = zeros + 1 if b == 0 else 0
    return out


def inject(stream, codec):
    for m in re.finditer(rb"\x00\x00(?:\x00)?\x01(..)", stream, re.DOTALL):
        if codec == "h264":
            coded = 1 <= (m[1][0] & 31) <= 5
        elif codec == "hevc":
            coded = ((m[1][0] >> 1) & 63) < 32
        else:
            coded = (m[1][1] >> 3) < 12
        if coded:
            return stream[:m.start()] + packet(codec) + stream[m.start():]
    raise ValueError(f"{codec} sample contains no coded slice")


def decode(stock, candidate, sample, codec):
    data = inject(sample.read_bytes(), codec)
    def command(build, tool, args):
        return subprocess.check_output([build / tool, "-v", "error", *args], input=data)
    source = ["-threads", "1", "-f", codec, "-i", "pipe:0"]
    sides = ["-export_side_data", "+film_grain"]
    frame_cmd = [*source, "-an", "-bitexact", "-c:v", "rawvideo", "-f", "framecrc", "pipe:1"]
    probe_cmd = [*sides, *source, "-show_frames", "-of", "json"]
    metadata = [json.loads(command(b, "ffprobe", probe_cmd)) for b in (stock, candidate)]
    if metadata[0] != metadata[1]:
        raise AssertionError(f"{sample.name}: frame metadata differs from stock")
    marked = sum(any(d["side_data_type"] == "Film grain parameters" for d in f.get("side_data_list", ()))
                 for f in metadata[0]["frames"])
    if not marked:
        raise AssertionError(f"{sample.name}: injected film grain absent from decoded metadata")
    drawn = [command(b, "ffmpeg", frame_cmd).splitlines() for b in (stock, candidate)]
    if drawn[0] != drawn[1]:
        raise AssertionError(f"{sample.name}: decoded pixels differ from stock")
    exported = [l for l in command(stock, "ffmpeg", [*sides, *frame_cmd]).splitlines() if l.startswith(b"0,")]
    decoded = [l for l in drawn[0] if l.startswith(b"0,")]
    changed = sum(a != b for a,b in zip(decoded,exported,strict=True))
    if not changed:
        raise AssertionError(f"{sample.name}: stock did not visibly synthesize grain; use native 8-bit YUV420P")
    return {"frames":len(decoded),"frames_with_metadata":marked,"frames_changed_by_grain":changed}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--avc", type=Path, action="append", default=[])
    p.add_argument("--hevc", type=Path, action="append", default=[])
    p.add_argument("--vvc", type=Path, action="append", default=[])
    p.add_argument("--report", type=Path)
    a=p.parse_args()
    stock,candidate=a.stock.resolve(),a.candidate.resolve()
    result={"direct":frame_probe(stock,candidate),"decoder":{}}
    for codec,files in (("h264",a.avc),("hevc",a.hevc),("vvc",a.vvc)):
        for sample in files:
            result["decoder"][sample.name]=decode(stock,candidate,sample,codec)
    if a.report:
        a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
