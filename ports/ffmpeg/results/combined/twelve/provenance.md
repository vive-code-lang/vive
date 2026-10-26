# Twelve-library build provenance

The Mac build started from `e0ef85cc40af98180965efd6a411c82dcdf320e7`. A new directory under `.research-cache/ffmpeg/releases/` held a Git archive of that revision’s `core` and `ports/ffmpeg` trees. All four build and pipeline reports in this directory were copied from that run. The standalone FLAC report used the same compiler and archive.

The compiler was built in the archived `core` directory with its pinned Lean 4.19.0 toolchain and `MACOSX_DEPLOYMENT_TARGET=14.0`. The retained `core-build.log` ends with `[204/204] Built nativeC` and `Build completed successfully.` Both FFmpeg profile builds passed this archived `nativeC` explicitly. The two stock/hybrid pairs had separate, fresh output directories. The archive's `media_build.py` exported the checked functions and built the twelve native libraries for each hybrid. The pipeline driver ran from the same archive.

```sh
ref=e0ef85cc40af98180965efd6a411c82dcdf320e7
root=$PWD
snap="$root/.research-cache/ffmpeg/releases/$ref"
mkdir -p "$snap"
git archive "$ref" core ports/ffmpeg | tar -x -C "$snap"
(cd "$snap/core" && lake build nativeC vive > "$snap/core-build.log" 2>&1)
for profile in checked builtin; do
    suite="$root/.research-cache/ffmpeg/vive-media-twelve-$profile"
    python3 "$snap/ports/ffmpeg/upstream/media_build.py" --profile "$profile" \
        --archive "$root/.research-cache/ffmpeg/n8.1.1.tar.gz" --out "$suite" \
        --native-c "$snap/core/.lake/build/bin/nativeC" --vive-revision "$ref" \
        --report "$snap/$profile-build.json" -j 7 > "$snap/$profile-build.log" 2>&1
    python3 "$snap/ports/ffmpeg/upstream/media_check.py" \
        --stock-build "$suite/stock" --vive-build "$suite/vive" \
        --vive-revision "$ref" --driver-revision "$ref" \
        --report "$snap/$profile-pipelines.json" > "$snap/$profile-pipelines.log" 2>&1
done
```

On the original Mac the two profiles ran concurrently. The compiler, source archive, twelve external libraries per hybrid, four final executables per profile, and the logs named above were retained in the ignored build directories. The committed reports include both registries and undefined symbols from all thirteen FFmpeg objects, and identify the pipelines actually exercised. [Restricted build](checked-macos-build.json) · [Builtin build](builtin-macos-build.json) · [Restricted pipelines](checked-macos-pipelines.json) · [Builtin pipelines](builtin-macos-pipelines.json)
