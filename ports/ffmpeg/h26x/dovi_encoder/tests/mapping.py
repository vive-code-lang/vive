"""Compare encoded Dolby Vision mapping bits and payload allocation against the pinned FFmpeg source."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PROVIDER = HERE.parent
PORT = PROVIDER.parents[1]
sys.path.insert(0, str(PORT))
from upstream.native_probe import compile_unit, relink


def baseline(source):
    def body(start, stop):
        i = source.index(start)
        return source[i:source.index(stop, i)]

    coefficients = body("static inline void put_ue_coef", "static int av_q2den")
    estimate = body("        buffer_size += 160;", "    }\n    if (vdr_dm_metadata_present)")
    mapping = body("        set_ue_golomb(pb, mapping->mapping_color_space);", "        memcpy(s->vdr[")
    return (coefficients + "\nstatic int stock_budget(const AVDOVIDataMapping *mapping) {\n"
            "    int buffer_size = 0;\n" + estimate + "    return buffer_size;\n}\n"
            "static void stock_write(PutBitContext *pb, const AVDOVIRpuDataHeader *hdr,\n"
            "                        const AVDOVIDataMapping *mapping) {\n" + mapping + "}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured FFmpeg 8.1.1 build containing ffmpeg and its libraries")
    parser.add_argument("provider", type=Path, help="built Dolby Vision encoder provider")
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    stock, provider = args.stock.resolve(), args.provider.resolve()
    source = (stock / "src/libavcodec/dovi_rpuenc.c").read_text()
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitizers else []
    with TemporaryDirectory() as temp:
        out = Path(temp)
        (out / "stock_mapping.h").write_text(baseline(source))
        driver = out / "mapping_probe.o"
        compile_unit(stock, "libavcodec/dovi_rpudec.c", HERE / "mapping_probe.c", driver,
                     [*flags, "-I", str(out), "-I", str(provider)])
        executable = out / "mapping_probe"
        relink(stock, driver, executable, [provider / "libvive_dovi_encoder.a", *flags], probe=True)
        subprocess.run([executable], check=True)


if __name__ == "__main__":
    main()
