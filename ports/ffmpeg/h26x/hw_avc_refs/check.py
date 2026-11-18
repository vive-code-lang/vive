"""Compare the actual Vulkan and VAAPI H.264 reference list builders on a CPU."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_unit_probe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("vive",type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for impl, prefix, picture in (("vaapi","vaapi_encode","VAAPI"), ("vulkan","vk_enc","Vulkan")):
            unit = "libavcodec/" + impl + "_encode_h264.c"
            opts = ("-DPICTURE="+picture+"EncodeH264Picture", "-DORDER="+prefix+"_h264_default_ref_pic_list")
            results = []
            for i,build in enumerate((args.stock,args.vive)):
                exe = Path(tmp) / "check"
                compile_unit_probe(build, unit, HERE/"check.c", exe, flags=(*opts, f"-DCHECKED={i}"))
                results.append(subprocess.check_output([exe]))
            if results[0] != results[1]:
                raise ValueError(impl + " reference list mismatch")
            print(f"{impl} matched {len(results[0])} reference indices and preserved singleton B lists")


if __name__ == "__main__":
    main()
