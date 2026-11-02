# VP9 raw reorder and picture parser

R52 installed the raw-reorder AVBSF and VP9 picture parser in both original FFmpeg 8.1.1 distributions. Its source is `f37113677257ce7e643f5546e00a1ea2474b9b14`. The original qualification is `c784cbbc0f9ea9d35e0efcdddd2c8e9bd5a125bd:ports/ffmpeg/results/vp9-reorder-parser-r52`. The public preparer restores the R51 `51cc2bed` compiler, the original checked source and an independent C registration from upstream. The checked adapters use the same local generated exports as the original build.

| Public study | Timed boundary | Qualification |
| --- | --- | --- |
| `ffmpeg-port-vp9-reorder` | Reuse one installed BSF across 192 traversals of the original 239-event real or 642-event reorder-heavy tape. | Compare every returned packet, timestamp, flag, side-data record and diagnostic. Also compare an independent archived film history. |
| `ffmpeg-port-vp9-parser` | Reuse the installed parser across 8,192 traversals of 74 real input packets or 640 traversals of 1,024 synthetic input packets. | Compare every returned byte, alias flag, profile, picture type, key-frame field, offset and timestamp with the original records. |

The two native `vp9-picture-class-*` cases isolate the checked first-byte classifier from parser bookkeeping. They use the complete original packet bytes and independent Clang++ and Rust controls. The original R52 decoded-film, FFprobe, FATE and changed-provider runs supplied separate conformance evidence.

`tapes.tar.xz` contains the minimum original event tapes and three complete reference histories. The real packet tapes derive from public FFmpeg VP9 test vectors. The original FFmpeg C and checked modules retain their upstream notices. The public source and host instructions are shared with the other registered format studies. [Build and run](../README.md)
