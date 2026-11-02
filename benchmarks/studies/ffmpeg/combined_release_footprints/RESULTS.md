# Combined release measurements

The Linux reissue produced all 162 complete executable measurements. In the first build directories, 120 files matched their original extents and 42 were 4,096 bytes larger. The 186 inventory entries resolve to 60 of these same original registry measurements. The [measurement file](qualification.json.gz) identifies each source, treatment, program and result.

| Original Vive source | Fields | Exact on first build | Recovered by a measured relink | Still one page larger |
| --- | ---: | ---: | ---: | ---: |
| `e216a76f` | 5 | 5 | 0 | 0 |
| `00c1180d` | 26 | 23 | 2 | 1 |
| `9251e633` | 15 | 11 | 1 | 3 |
| `75e05043` | 34 | 26 | 2 | 6 |
| `5d8e9938` | 35 | 25 | 3 | 7 |
| `0dd68e59` | 35 | 24 | 5 | 6 |
| `c76fe193` | 12 | 6 | 5 | 1 |

## Registered FFmpeg, FFprobe and FFplay

A separately built eighth-release restricted SDK reproduced all six original file extents. The stock edition registered 83 decoders and the checked edition registered 84, including `vp8_vive`. Both registered 61 encoders, 95 demuxers, 57 muxers, 30 filters and 14 protocols. The checked caller objects referenced 375 distinct checked symbols across 76 objects and 388 references.

| Program | Stock bytes | Checked bytes | Difference |
| --- | ---: | ---: | ---: |
| FFmpeg | 12,223,848 | 13,141,464 | 917,616 |
| FFprobe | 12,018,872 | 12,948,776 | 929,904 |
| FFplay | 11,970,240 | 12,887,848 | 917,608 |

For FFmpeg, the text section grew by 709,347 bytes and read-only data grew by 86,288 bytes. Each checked build includes its registered port code and the corresponding upstream callers. For a comparison that holds the application source fixed across the two unified-compiler study pins, run `ffmpeg-exports-recoder-unification`.

## Build directory effect

Two builds from the same eighth-release checked inputs had equal text, data, BSS and unwind section sizes in all three tools. The second build stored a 450-byte longer configure command. Its read-only data was 1,472 bytes larger in each program. The configure arguments differed in the paths passed through `--extra-cflags`, `--extra-ldflags` and `--extra-libs`.

The control recompiled the two command-tool objects and seven library version objects that contain the configure string, then linked the same checked SDK again. It replaced the 9,290-byte configuration with the 8,840-byte configuration from the matched restricted SDK. FFmpeg went from 13,145,560 to 13,141,464 bytes, and FFplay went from 12,891,944 to 12,887,848 bytes. FFprobe stayed at 12,948,776 bytes. All three tools produced the same 112-line format roster before and after.

The public diagnostic takes an existing Linux SDK and the configuration line from a matched build. It retains the recompiled object names, changed executables and roster checks.

```sh
"$reference/ffmpeg" -version | sed -n '/^configuration: /p' > /tmp/vive-reference-config.txt
python3 benchmarks/studies/ffmpeg/combined_release_footprints/metadata.py \
  --sdk "$candidate" --configuration /tmp/vive-reference-config.txt \
  --work /tmp/vive-release-metadata-control --jobs 4
```

## Held configuration across releases

The relinks covered every discrepant file across 23 SDK configurations, including two registered standalone applications linked against those libraries. The measured eighth-release configuration restored two files. For 39 other files, using the same directory spelling while keeping each program's own feature switches restored 14 original extents. The remaining stock configuration contained no task directory to substitute, and its repeat stayed one page larger.

The ninth-release producer separately recorded its source directory. Substituting that directory while keeping the SDK link directory fixed restored five of six ninth-release fields, including two additional matches. Across both controls, 138 of the 162 original extents were reproduced and 24 remain 4,096 bytes larger. The original reports identify the component sources, features and sizes. Whole-file identity requires comparing the original and reissued executables. [Recover the 24 original link inputs in issue #271](https://github.com/vive-code-lang/vive/issues/271)

## Standalone application compiler choices

The third-release VP8 builder selects its compiler with `--cc`. Its GNU C control produced 161,024 bytes. Passing Clang reproduced the original 162,184 bytes. The later standalone MOV and probe builders select their compiler through `CC`. All five later original extents were recovered with the Ubuntu system `cc`.

For the eighth release, the standalone probe measured 199,920 bytes under Clang and 182,304 bytes under GNU C. MOV measured 93,240 and 96,856 bytes respectively. These are standalone applications. The registered SDKs continued to use Clang.

## Source and artifact identity

A source cache inside a Git checkout had marked the first release ready while 125 files still differed from its original source. The corrected preparer selected a separate source and build directory for that edition. All 12 original and corrected editions then matched the external source reference, and every valid external cache remained reusable.

Nine public Git revisions and the [scoped release deltas](sources/README.md) reproduced all 5,461 original input occurrences across the seven releases. The five corrected treatments reproduced a further 4,058 source occurrences. Each comparison used the corresponding original Git file. The eighth-release compiler built from its 140 public-reconstructible inputs matched the complete 34,655,128-byte compiler built from the original checkout.

Archived R23 and R24 stock FFmpeg and FFprobe programs matched each other byte for byte. Their file extents also matched the rebuilt fourth-, fifth- and sixth-release built-in stock editions, at 26,648,840 and 26,452,088 bytes. The whole files differed in all six earlier-versus-later comparisons.

The retained original development reports also contain FATE, media and mutation results. The fresh footprint observations use the complete ELF files, section measurements and program/registration checks described above.

