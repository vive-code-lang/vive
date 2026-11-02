# ATI VCR1 registered carry policies and bounds branches

The default compares release stock, the released issued row and the short-carry row over one complete 128-frame resident pass. `--all-jobs` restores the two FFmpeg editions, twelve-pass residents, complete file and stdin commands, compiler and decoder instruction counts, and six retired bounds branches in the registered row. The `schedule.py` command below replays the original admitted orders and repetition counts.

On the Xeon Platinum 8573C the prepared default took 1.43 s and the complete registered job set took 33.28 s. All selected programs reproduced every byte of the 3,649,536-byte film. [Output and timing checks](scope-qualification.json)

The original fixed schedule compared stock, the released `425de267` provider and the `f7a61673` short-carry source. The registered short/issued wall ratios were 0.964× on release FFmpeg and 0.978× on Git FFmpeg. The corresponding fresh source ratios were 0.996× and 1.002×. The original and fresh file/stdin CPU ratios remain separate in the qualification. [ATI packed-byte addition](https://github.com/vive-code-lang/vive/issues/212)

The original record contains 116 attempts, 72 accepted groups and 44 exclusions. Replaying the 72 accepted orders launches 360 native children. A resident child makes 12 passes over the 128 original packets and returns the last film. Each file or stdin observation averages two complete FFmpeg children, each returning all 3,649,536 dense bytes. The original resident source is byte-identical to the maintained 2,358-byte caller.

The linked providers contain seven checked exports for shape, packet extent, chroma row, plane, disjointness, pair table and pixel row. The `bca65751` packed source changes the pair table and its row consumer together. The `5e77e205` parent and `2d40e8d5` selective compiler each issue the complete source-specific archive. The released `6df60cc2` compiler uses its actual 14,179-byte runtime header and allocation include. All 98 physically retained C files, 98 objects and 14 archives matched the rebuilt artifacts. All 16 source and original participants returned the complete film.

The one-pass profiles cover the registered decoder, the checked pixel row and the two stock decoders. Every retained instruction count matched its original. The fresh source build matched all eight checked row counts. Its ten inclusive decoder counts were each 222 instructions lower. The ten separate instruction-addressed row profiles toggle `vive_vcr1_row` and inspect its private `vv_p_0` body. Each program executes six bounds branches 1,520,640 times in total. Three sites execute 304,128 times each and three execute 202,752 times each. All 60 offsets, branch conditions, preceding instructions, retirements and conditional branch counts matched on both replays. Simulated misses matched 60/60 sites on the retained programs and 54/60 on the fresh links.

The unscored carry intervention changes exactly 3,170,304 luma samples. All four original and four rebuilt marked programs returned the independently predicted film over file, stdin, resident and both held-frame routes. The held-frame clients preserved the first 16,016 packet bytes.

## Replay

Stage the original port and compiler roles from the public recipes. Supply the independent FFmpeg 8.1.1 release tarball, the n8.1.1 Git source archive and the 176×144 ATI VCR1 FATE movie. These commands use Linux Clang 18, Lean 4.19.0, GNU binutils and Valgrind Callgrind.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage vcr1-r38-row-controls --sources "$sources"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build vcr1-r38-row-controls --sources "$sources" --cache "$cache" --archive "$git_tar" --tool release="$release_tar" --cc clang-18
python3 benchmarks/studies/ffmpeg/run.py port-vcr1-r38-row-controls --sources "$sources" --cache "$cache" --input film="$film" --artifacts "$samples" --cpu "$cpu"
python3 benchmarks/studies/ffmpeg/reservation_products/images/vcr1_rows/schedule.py vcr1-r38-row-controls --sources "$sources" --cache "$cache" --input film="$film" --artifacts "$ordered" --cpu "$cpu"
python3 benchmarks/studies/ffmpeg/reservation_products/images/vcr1-r38-row-controls/interventions.py --sources "$sources" --cache "$cache" --archive "$git_tar" --release "$release_tar" --film "$film" --packets "$samples/film.packets" --golden "$samples/film.golden" --artifacts "$interventions"
```

The full process records, separate marked counters, source comparisons and original participant orders accompany the compact qualification. [Qualification](qualification.json) · [Raw numerical evidence](../../../../../results/2026-11-02-history/evidence/ffmpeg/registered-r013/vcr1-r38-row-controls.json.gz)

Vive sources use Apache-2.0 WITH LLVM-exception. The FFmpeg patch context and linked upstream code retain their original licenses. The ATI FATE movie is an external test fixture. [Project licensing](../../../../../../docs/licensing.md)
