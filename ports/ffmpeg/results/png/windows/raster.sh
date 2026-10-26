#!/bin/sh
# Source trees contain baseline, length-only, explicit-offset, and window PNG implementations.
set -eu
if [ "$#" != 7 ]; then
    echo 'usage: sh raster.sh NATIVE_C BASE LENGTH OFFSET WINDOW FIXTURE_ROOT OUT' >&2
    exit 2
fi
native=$1
base=$2
limit=$3
offset=$4
window=$5
fixtures=$6
out=$7
self=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cc=${CC:-clang-18}
mkdir -p "$out"
python3 "$self/replay.py" raster-inputs --root "$fixtures" --out "$out"
for variant in base limit offset window; do
    case $variant in
        base) tree=$base; name=vive_png_base ;;
        limit) tree=$limit; name=vive_png_limit ;;
        offset) tree=$offset; name=vive_png_offset_real ;;
        window) tree=$window; name=vive_png_window_real ;;
    esac
    "$native" export "$tree/ports/ffmpeg/png_file_raster.vive" png_file_render "$name" > "$out/$variant.c"
    "$cc" -std=c11 -O3 -march=x86-64-v3 -I"$window/core/runtime" -c "$out/$variant.c" -o "$out/$variant.o"
done
"$cc" -std=c11 -O3 -march=x86-64-v3 -c "$self/raster-bridge.c" -o "$out/bridge.o"
cd "$out"
"$cc" -std=c11 -O3 -march=x86-64-v3 "$self/raster.c" base.o limit.o offset.o window.o bridge.o -o forward
"$cc" -std=c11 -O3 -march=x86-64-v3 "$self/raster.c" bridge.o window.o offset.o limit.o base.o -o reverse
./forward check
./forward > raster-forward.tsv
./reverse > raster-reverse.tsv
