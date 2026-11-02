# Registered checksum muxers

These studies execute FFmpeg 8.1.1's `hash`, `md5`, `streamhash`, `framecrc`, `framehash` and `framemd5` muxers. Each accepts the original one-minute AVI and checks the complete output wire. The resident client loads the 906 AVPackets before the clock starts, then calls the registered header, packet and trailer methods. The file and stdin selections time the entire FFmpeg process with the original argument vectors. [Original clock cases](clock-cases.json) · [Registered packet timer](source/resident.c)

```bash
cache=/tmp/vive-checksum-muxers
prepare=benchmarks/studies/ffmpeg/reservation_products/prepare.py
python3 "$prepare" stage checksum-muxers --cache "$cache"
python3 "$prepare" build checksum-muxers --cache "$cache" --cc clang-18 --jobs 8
export VIVE_FFMPEG_CACHE="$cache"
./benchmarks/bench study ffmpeg-checksum-framehash
./benchmarks/bench study ffmpeg-checksum-md5 -- --mode pipe
./benchmarks/bench study ffmpeg-checksum-cohort -- --cohort unification --out /tmp/checksum-quick.json
```

Source staging reconstructs the exact checked programs at `840180dd` and the original `918b011b` compiler from public Git trees and a 3,568-byte delta to two checked inputs. The host adapter patch rebuilds the original three AVFormat members. The release uses externally linked checked exports. The Git build embeds the same six procedures into the registered callers. The two public frozen compilers use the same input programs and host adapters. Their source loader spellings of the storage import are applied during source preparation. FFmpeg's AVHash and digest algorithms are shared across the registrations. [Source roles and public witnesses](study.json) · [Registration patch](source/ffmpeg.patch) · [Issuer and archive build](provider.py)

The cold build needs FFmpeg's C toolchain, Make, NASM and Lean 4.19.0. Existing compilers can be passed as `--tool historical-core=DIR --tool before-core=DIR --tool after-core=DIR`. Existing configured FFmpeg build directories can be supplied as `--tool archive-sdk=DIR --tool git-sdk=DIR`. The original FATE asset is downloaded once. Pass `--film FILE` to the study for a local copy. The 18 retained output wires cover each format and boundary. [FFmpeg FATE input](https://fate-suite.ffmpeg.org/tscc/oneminute.avi) · [Complete wires](wires.tar.xz)

The default selects one four-arm group per format and boundary. `--original` restores all 24 orderings per cell, 16 resident passes and four CLI children per arm. Use `--cohort historical` for release native/external and Git feature-off/embedded, or `--cohort unification` for the pre/post pair in both distributions. Supplying `--cpu N --sibling M` pins the clock at nice 19, checks restricted tasks against the worker's available cpuset and rejects each group unless its sibling was at least 95% idle for every arm and the group as a whole. Start the launcher with its normal worker affinity so it can inspect both CPUs. The retained 432-group run and its 6,228 children remain separately identifiable. [Original results](original-results.json.gz) · [Measurement and comparison code](run.py)

```bash
./benchmarks/bench study ffmpeg-checksum-framehash -- --mode resident --cohort historical --original
./benchmarks/bench study ffmpeg-checksum-cohort -- --cohort unification --original \
  --cpu 48 --sibling 49 --out /tmp/checksum-frozen.json
```

The launcher also reads an existing FFmpeg sample tree through `FATE_SAMPLES`, or accepts one movie with `--film PATH`. For a long quiet-sibling run, pass `--journal /tmp/checksum-groups.jsonl` to retain accepted orders across interruptions. Repeating the same command resumes that journal.

The `--original-products DIR` option accepts the extracted original material when available. A wire mismatch saves both the expected and actual bytes and reports the directory. FFmpeg source and retained port material keep their original LGPL-2.1-or-later notices. [Upstream licenses](../../../../../../ports/ffmpeg/upstream/licenses)

The two frozen runs cover all six muxers and 18 resident, file and kernel-pipe workloads. The packet-prefix controls explain the wide signed-field comparison with Clang C++ and Rust. [Full FFmpeg results](RESULTS.md) · [Packet-prefix controls](diagnostics/RESULTS.md)
