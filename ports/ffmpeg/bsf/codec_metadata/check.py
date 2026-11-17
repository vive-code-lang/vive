"""Compare two public AVBSF clients linked against stock and checked FFmpeg."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import subprocess
import tempfile

from .samples import (APV, AV1, AV1_INTER, AV1_MONO_SEQ, AV1_RGB_SEQ, MPEG2,
                      VP9, VP9_444, VP9_INTER, VP9_INTRA)


@dataclass(frozen=True)
class Case:
    description: str
    codec: str
    options: str
    packets: tuple
    extra: bytes = b""
    side: bytes = b""
    invalid: tuple = ()
    init_error: bool = False
    changed: bool = False
    warning: str = ""
    warning_count: int = 1


def cases(apv_file):
    vp9_superframe = VP9 + VP9_INTER + bytes([0xc1, len(VP9), len(VP9_INTER), 0xc1])
    yield Case("VP9 key and inter", "vp9", "", (VP9, VP9_INTER))
    yield Case("VP9 color and range", "vp9", "color_space=bt709:color_range=pc", (VP9, VP9_INTER), changed=True)
    yield Case("VP9 superframe", "vp9", "color_space=bt2020", (vp9_superframe,), changed=True)
    yield Case("VP9 profile 0 repeated RGB warning", "vp9", "color_space=rgb",
               (VP9, VP9), warning="RGB incompatible")
    yield Case("VP9 profile 1 RGB range", "vp9", "color_space=rgb:color_range=tv",
               (VP9_444, VP9_444), changed=True, warning="implicitly sets color range")
    yield Case("VP9 intra-only profile 0 implicit color", "vp9", "color_space=bt709",
               (VP9_INTRA, VP9_INTRA), warning="automatically BT.601")
    yield Case("VP9 corrupt frame and recovery", "vp9", "color_space=bt601",
               (VP9[:5], VP9), invalid=(0,))

    seq = MPEG2[:MPEG2.index(bytes.fromhex("000001b8"))]
    seq_only = MPEG2[:MPEG2.index(bytes.fromhex("000001b5"))]
    # Sequence display extension with explicit colour description and 64x64 display size.
    display = bytes.fromhex("000001b52b090e0901020200")
    frame_with_display = MPEG2.replace(seq, seq + display, 1)
    yield Case("MPEG-2 passthrough", "mpeg2", "", (MPEG2, frame_with_display))
    for aspect in ("4/3", "16/9", "221/100", "3/2"):
        yield Case("MPEG-2 aspect " + aspect, "mpeg2", "display_aspect_ratio=" + aspect,
                   (MPEG2,), changed=aspect != "3/2")
    yield Case("MPEG-2 extended frame rate", "mpeg2", "frame_rate=120/1", (MPEG2,), changed=True)
    yield Case("MPEG-2 display extension insertion", "mpeg2",
               "video_format=3:colour_primaries=9:transfer_characteristics=16:matrix_coefficients=9",
               (MPEG2,), changed=True)
    yield Case("MPEG-2 existing display extension", "mpeg2", "matrix_coefficients=1",
               (frame_with_display,), changed=True)
    yield Case("MPEG-2 stream and packet extradata", "mpeg2", "video_format=6",
               (MPEG2,), extra=seq, side=seq, changed=True)
    yield Case("MPEG-1 header warning once", "mpeg2", "video_format=3",
               (seq_only, seq_only, MPEG2), warning="actually MPEG-1")
    for option in ("colour_primaries", "transfer_characteristics", "matrix_coefficients"):
        yield Case("MPEG-2 forbidden " + option, "mpeg2", option + "=0", (MPEG2,), init_error=True)
    yield Case("MPEG-2 truncated sequence and recovery", "mpeg2", "", (seq_only[:5], MPEG2), invalid=(0,))

    td, seq = AV1[:2], AV1[2:14]
    padding = bytes.fromhex("7a02ab80")
    yield Case("AV1 passthrough", "av1", "", (AV1, AV1_INTER))
    yield Case("AV1 remove delimiter and padding", "av1", "td=remove:delete_padding=1",
               (AV1 + padding + padding, AV1_INTER), changed=True)
    yield Case("AV1 insert missing delimiter", "av1", "td=insert", (AV1[len(td):], AV1), changed=True)
    yield Case("AV1 colors and chroma", "av1",
               "color_primaries=9:transfer_characteristics=16:matrix_coefficients=9:color_range=pc:chroma_sample_position=colocated",
               (AV1,), changed=True)
    yield Case("AV1 tick rate and interval", "av1", "tick_rate=60000/1001:num_ticks_per_picture=2",
               (AV1,), changed=True)
    yield Case("AV1 ticks without rate", "av1", "num_ticks_per_picture=3", (AV1,))
    yield Case("AV1 stream and packet extradata", "av1", "td=insert:color_range=pc",
               (AV1[2:],), extra=seq, side=seq, changed=True)
    yield Case("AV1 RGB range is implicit", "av1", "color_range=tv",
               (AV1_RGB_SEQ,), warning="cannot be set on RGB")
    yield Case("AV1 monochrome chroma position", "av1", "chroma_sample_position=vertical",
               (AV1_MONO_SEQ,), warning="can only be set for 4:2:0")
    yield Case("AV1 malformed OBU and recovery", "av1", "td=insert", (b"\x0a\x80", AV1), invalid=(0,))

    other = APV[:8] + b"\x02" + APV[9:]
    yield Case("APV primary passthrough", "apv", "", (APV,))
    yield Case("APV all options", "apv",
               "color_primaries=9:transfer_characteristics=16:matrix_coefficients=9:full_range_flag=pc",
               (APV,), changed=True)
    yield Case("APV partial color update", "apv", "color_primaries=255", (APV,), changed=True)
    yield Case("APV nonprimary", "apv", "matrix_coefficients=1", (other,))
    yield Case("APV mixed PBUs", "apv", "full_range_flag=pc", (other + APV[4:],), changed=True)
    yield Case("APV corrupt PBU and recovery", "apv", "color_primaries=9", (APV[:10], APV), invalid=(0,))
    if apv_file:
        data = apv_file.read_bytes()
        packets = []
        while data:
            size = int.from_bytes(data[:4], "big")
            assert 0 < size <= len(data) - 4
            packets.append(data[4:4 + size])
            data = data[4 + size:]
        yield Case("APV FATE access units", "apv", "full_range_flag=pc:color_primaries=9",
                   tuple(packets), changed=True)


def run(clients, case, directory):
    def write(name, data):
        if not data:
            return "-"
        path = directory / name
        path.write_bytes(data)
        return str(path)

    filter_name = case.codec + "_metadata"
    arguments = ["mpeg2video" if case.codec == "mpeg2" else case.codec,
                 filter_name + ("=" + case.options if case.options else ""),
                 write("extra", case.extra), write("side", case.side),
                 *(write(str(i), packet) for i, packet in enumerate(case.packets))]
    traces = [subprocess.check_output([client, *arguments]) for client in clients]
    assert traces[0] == traces[1], case.description
    lines = traces[0].decode().splitlines()
    if case.init_error:
        assert "init -22" in lines, (case.description, lines)
        return
    assert "init 0" in lines, (case.description, lines)
    returns = [int(line.split()[1]) for line in lines if line.startswith("receive ")]
    assert len(returns) == len(case.packets), case.description
    for i, result in enumerate(returns):
        assert (result < 0 if i in case.invalid else result == 0), (case.description, lines)
    payloads = [bytes.fromhex(line[7:]) for line in lines if line.startswith("packet ")]
    if case.changed:
        assert payloads[0] != case.packets[0], case.description
    if case.extra:
        assert "extra " + case.extra.hex() not in lines, case.description
    if case.side:
        assert "side-1 bytes " + case.side.hex() not in lines, case.description
    if case.warning:
        assert sum(case.warning in line for line in lines) == case.warning_count, (case.description, lines)


def build_client(root, archive, path, cc):
    source = Path(__file__).with_name("client.c")
    subprocess.run([cc, "-std=c11", "-I", root, "-I", root / "src", source,
                    root / "libavcodec/libavcodec.a", root / "libavutil/libavutil.a",
                    *archive, "-lm", "-pthread", "-o", path], check=True)
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("archive", type=Path, help="checked libvive_codec_metadata.a")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--apv-sample", type=Path, help="also read a length-prefixed FATE APV file")
    args = parser.parse_args()
    all_cases = list(cases(args.apv_sample))
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        clients = [build_client(args.stock, [], work / "stock", args.cc),
                   build_client(args.checked, [args.archive], work / "checked", args.cc)]
        for case in all_cases:
            run(clients, case, work)
    print(f"{len(all_cases)} public AVBSF stock/checked comparisons passed")


if __name__ == "__main__":
    main()
