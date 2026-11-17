"""Build the checked VVC partition predictors and their immutable geometric masks."""
import ctypes
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build

GEOMETRY = HERE / "geometry.vive"
PREDICT = HERE / "prediction.vive"
GROUPS = ((PREDICT, ("vvc_partition_gpm", "vvc_partition_affine"), (PREDICT, GEOMETRY)),
          (GEOMETRY, ("vvc_partition_chroma",), (GEOMETRY,)))
ROOTS = {source.name: roots for source, roots, _ in GROUPS}
NATIVE = NativeLibrary(HERE, "vvc_inter_partitions.h", "vvc_inter_partitions_adapter.h",
                       "VIVE_VVC_PARTITIONS_LOCAL", "libvive_vvc_inter_partitions.a", GROUPS,
                       host_headers=("affine_adapter.h",))
FLAGS = ("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc,mov,matroska",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def mask_object(out, core, native, cc, flags):
    # Evaluating the Surface formula on the build host also supports cross compilation.
    # Only the target's immutable table is linked, with FFmpeg's original data symbol.
    with tempfile.TemporaryDirectory(dir=out) as temporary:
        work = Path(temporary)
        symbol = "vive_build_vvc_partition_masks"
        subprocess.run([native, "export-many", GEOMETRY, work, "vvc_partition_masks", symbol], check=True)
        host = work / "mask-builder.so"
        subprocess.run([os.environ.get("HOSTCC", "cc"), "-std=c11", "-O2", "-shared", "-fPIC", "-I",
                        core / "runtime", work / (symbol + ".c"), "-o", host], check=True)
        generate = getattr(ctypes.CDLL(str(host)), symbol)
        generate.argtypes = (ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t)
        generate.restype = ctypes.c_bool
        side = 112
        count = side * side
        masks = (ctypes.c_uint8 * (6 * count))()
        if not generate(masks, len(masks)):
            raise RuntimeError("could not generate VVC geometric partition masks")
        data = out / "gpm_weights.c"
        with data.open("w") as stream:
            stream.write("#include <stdint.h>\nconst uint8_t ff_vvc_gpm_weights[6][112*112] = {\n")
            for bank in range(6):
                stream.write("{\n")
                for start in range(bank*count, (bank+1)*count, side):
                    stream.write(",".join(map(str, masks[start:start+side]))+",\n")
                stream.write("},\n")
            stream.write("};\n")
        obj = out / "gpm_weights.o"
        subprocess.run([cc, "-std=c11", "-fPIC", *flags, "-c", data, "-o", obj], check=True)
        return obj


def library(out, core, native, cc, cflags=(), local_exports=False):
    archive = NATIVE.build(out, core, native, cc, local_exports, flags=cflags)
    subprocess.run(["ar", "rcs", archive, mask_object(out, core, native, cc, cflags)], check=True)
    return archive


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="vvc/inter", groups=ROOTS, version3=False)

