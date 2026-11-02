# ATI VCR1 source and compiler controls

The default compares release stock, the held source and parent issuer, the selected source and packed issuer, and an independently linked copy of the selected program. Each resident child decodes one complete 128-frame ATI film. `--all-jobs` restores five resident passes on all 12 release/Git programs and the registered decoder, pair and row guest instruction profiles. The `schedule.py` command below replays the original admitted orders and repetition counts.

On the Xeon Platinum 8573C the prepared default took 1.48 s and the complete registered job set took 27.46 s. All selected programs reproduced every byte of the 3,649,536-byte film. [Output and timing checks](scope-qualification.json)

On the original `1ad68973` carry, the broad `fa031fb4` compiler increased registered process CPU to 1.076/1.078× its `5e77e205` parent on release/Git FFmpeg. On `40c68cd4`, which computes the next four-pixel carry independently, the same compiler took 0.905/0.903× its parent. Applying both changes took 0.680/0.684× the original checked time and 1.455/1.460× stock. The fresh source build reproduced the direction on both inputs, at 1.076/1.078× and 0.921/0.913× respectively. [ATI packed-byte addition](https://github.com/vive-code-lang/vive/issues/212)

Each child calls the registered AVCodec decoder five times over the 128-packet ATI movie. The original native caller measures wall and process CPU over all 640 frames, including the final pass’s dense-frame copy. Every child returns 3,649,536 independently checked YUV410P bytes. The six-arm schedule has 72 groups and 432 children. Its null is a byte-identical copy of the independent-carry broad image. The earlier fixed-source panel has 96 groups and 384 children. Its source and retained-actor replays use the original orders, the later matched `1ad` participants and a separate copy of their broad image for that earlier null. The original four-arm process records accompany those replays.

The six-arm links hold four members of the five-member provider and replace `vive_vcr1_row`. All 30 archived C files, 30 objects and six archives across the original carry, separate carry and deliberately altered carry match their regenerated products byte for byte. The `2d40e8d5` policy chooses the parent’s complete archive on `1ad` and the broad archive on the two separate-carry inputs. Its 15 C files, 15 objects, three archives and 16 complete FFmpeg, FFprobe, stripped resident and symbol-bearing resident images matched their selected references.

The one-pass Callgrind rows mark `vcr1_decode_frame`, `vive_vcr1_pairs` and `vive_vcr1_row` on eight source/issuer/origin programs. The retained participants reproduced all 24 original instruction counts. The fresh narrow SDK matched all 16 pair and row counts. Each inclusive decoder count was 200 instructions lower. Simulated branch fields retain their separate linked-program observations.

The unscored source intervention adds one to the next four-pixel carry. Independent full-film reconstruction changes exactly 3,170,304 luma samples. All four original and six fresh programs returned the predicted film over file, stdin and the resident API. The held-frame clients also returned the predicted film and retained the first packet’s 16,016 bytes on both file and stdin.

## Replay

Stage the original port and compiler roles from the public recipes. Supply the independent FFmpeg 8.1.1 release tarball, the n8.1.1 Git source archive and the 176×144 ATI VCR1 FATE movie. These commands use Linux Clang 18, Lean 4.19.0, GNU binutils and Valgrind Callgrind.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage vcr1-compiler-carry --sources "$sources"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build vcr1-compiler-carry --sources "$sources" --cache "$cache" --archive "$git_tar" --tool release="$release_tar" --cc clang-18
python3 benchmarks/studies/ffmpeg/run.py port-vcr1-compiler-carry --sources "$sources" --cache "$cache" --input film="$film" --artifacts "$samples" --cpu "$cpu"
python3 benchmarks/studies/ffmpeg/reservation_products/images/vcr1_rows/schedule.py vcr1-compiler-carry --sources "$sources" --cache "$cache" --input film="$film" --artifacts "$ordered" --cpu "$cpu"
python3 benchmarks/studies/ffmpeg/reservation_products/images/vcr1_rows/schedule.py vcr1-compiler-carry --four-arm --sources "$sources" --cache "$cache" --input film="$film" --artifacts "$earlier" --cpu "$cpu"
python3 benchmarks/studies/ffmpeg/reservation_products/images/vcr1-compiler-carry/interventions.py --sources "$sources" --cache "$cache" --archive "$git_tar" --release "$release_tar" --film "$film" --packets "$samples/film.packets" --golden "$samples/film.golden" --artifacts "$interventions"
```

The full process records, separate marked counters, source comparisons and original participant orders accompany the compact qualification. [Qualification](qualification.json) · [Raw numerical evidence](../../../../../results/2026-11-02-history/evidence/ffmpeg/registered-r013/vcr1-compiler-carry.json.gz)

Vive sources use Apache-2.0 WITH LLVM-exception. The FFmpeg patch context and linked upstream code retain their original licenses. The ATI FATE movie is an external test fixture. [Project licensing](../../../../../../docs/licensing.md)
