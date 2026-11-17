"""Compare the registered raw AVC parameters, coded headers and decoded I_PCM pictures."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.tests.hw_parameters import registered_probe


def golomb(n):
    code = f"{n + 1:b}"
    return "0" * (len(code) - 1) + code


def pcm_idr(depth, width, height):
    # A single intra PCM macroblock isolates the parameter sets from motion,
    # inverse transforms, rate control and the physical encoder implementation.
    bits = golomb(0) + golomb(2) + golomb(0) + "00000000" + golomb(0) + "00" + golomb(0) + golomb(25)
    bits += "0" * (-len(bits) % 8)
    expected = bytearray()
    for plane, side in enumerate((16, 8, 8)):
        for y in range(side):
            for x in range(side):
                value = (plane * 163 + x * 37 + y * 23) % (1 << depth)
                bits += f"{value:0{depth}b}"
                if x < (width if plane == 0 else width // 2) and y < (height if plane == 0 else height // 2):
                    expected.extend(value.to_bytes(1 if depth == 8 else 2, "little"))
    bits += "10000000"
    data = bytearray()
    zeros = 0
    for i in range(0, len(bits), 8):
        value = int(bits[i:i + 8], 2)
        if zeros == 2 and value <= 3:
            data.append(3)
            zeros = 0
        data.append(value)
        zeros = zeros + 1 if value == 0 else 0
    return b"\0\0\0\1\x65" + data, expected


def check(native, surface):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        probe = registered_probe(native, surface, work, HERE / "probe.c",
            params=Path("libavcodec/hw_base_encode_h264.c"), levels=Path("libavcodec/h264_levels.c"),
            init="ff_hw_base_encode_init_params_h264", original="stock_avc_parameters", root="vive_hwa_parameters",
            backends=(("h264_vulkan", "vulkan_encode_h264"), ("h264_vaapi", "vaapi_encode_h264"),
                      ("h264_d3d12va", "d3d12va_encode_h264")), level_symbols=("ff_h264_guess_level",))
        subprocess.run([probe, work], check=True)
        plane_bytes = 0
        for i in range(4):
            depth, width, height = (10 if i & 2 else 8), (12 if i & 1 else 16), (14 if i & 1 else 16)
            slice_nal, expected = pcm_idr(depth, width, height)
            stream = (work / f"pcm-{i}.h264").read_bytes() + slice_nal
            for build in (native, surface):
                command = [build / "ffmpeg", "-hide_banner", "-v", "error", "-xerror", "-threads", "1",
                           "-f", "h264", "-i", "pipe:", "-f", "rawvideo", "pipe:"]
                actual = subprocess.run(command, input=stream, capture_output=True, check=True).stdout
                if actual != expected:
                    raise ValueError(f"{build.name}, picture {i}: expected {len(expected)} active bytes, got {len(actual)}")
            plane_bytes += len(expected)
        print(f"Four registered 8/10-bit decoded pictures including crop and HRD, {plane_bytes} known active bytes per build")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("surface", type=Path)
    args = parser.parse_args()
    check(args.native.resolve(), args.surface.resolve())
