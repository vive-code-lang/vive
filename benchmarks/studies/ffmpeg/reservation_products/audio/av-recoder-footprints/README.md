# Five linked two-worker AV recoders

The original Linux study measured the complete unstripped executable and its ELF `.text` section at five application revisions. It used one Core issuer, Ubuntu Clang 18.1.3 and the same full FFmpeg 8.1.1 hybrid libraries. The executable also contains the other public media commands and their linked FFmpeg code. [Original linked-size table](../../../../../../ports/ffmpeg/recode/av/README.md)

```sh
./benchmarks/bench study ffmpeg-av-recoder-linked-footprints
./benchmarks/bench study ffmpeg-av-recoder-linked-footprints --history
```

The source command builds the two exact nativeC issuers with Lean 4.19.0. It restores the original twelve FFmpeg callbacks at `3a706b671`, their `4f0088599` issuer and the image2 close patch at `ebfb94e4e`. It configures upstream FFmpeg `239f2c733` using the original builtin profile. Each application tree invokes its original `ports/ffmpeg/build.py --parallel-recode` with issuer `07ba3363c` and links against that one hybrid SDK. The Linux release review compared 197 callback compiler inputs, 35 checked modules and patches, 40 supporting files and 32 generated callback units. [Original library comparison](../../../../../../ports/ffmpeg/results/recode/parallel/c2be66d/linux/library-comparison.json) · [Recorded build and link arguments](../../../../../../ports/ffmpeg/results/recode/av/00f9b02/linux/admission/build.json)

Each warm run uses `size -A` on the real ELF and reads the complete file extent. The original four-picture video-first-EOF fixture supplies the video and 20,113 mono PCM samples. The receiver compares every compressed packet and timestamp with independent stock FFmpeg, then compares the complete decoded video and PCM. The horizontal-flip releases also exercise their filtered command. The two AV releases exercise both file and stdout, including the initial release’s absent stdout duration and the corrected release’s emitted duration. These checks accompany the static measurements. [Original AV grader](../../../../../../ports/ffmpeg/recode/av/check.py) · [Original duration grader](../../../../../../ports/ffmpeg/recode/av/duration.py)

`--stage-only` restores the pinned compiler, callback, application and grader inputs from an ordinary Vive Git store. All ten Vive revisions appear in the source inventory produced by that command. An authorized shallow checkout can fetch the recorded revisions from `origin`. Use `--repo` for another such store, `--cache` or `VIVE_FFMPEG_CACHE` for the FFmpeg cache, and `--archive` for the pinned n8.1.1 source tarball. Linux x86-64, Lean 4.19.0, Clang, NASM, zlib development headers, GNU make, Git and GNU binutils are needed for a cold build. `--sdk` accepts an existing matching full hybrid build, while `--stock` and `--ffprobe` select the independent FFmpeg 8.1.1 commands. `--products DIR` inspects supplied `ROLE/vive-ffmpeg` executables. `--output FILE` retains the measurements.

The retained release configuration explicitly enables PIC in both builtin FFmpeg builds. The SDK receiver passes that recorded configure command to the original media builder. Source-built application roles retain every actual compiler/export argument and working directory in their `compile.json` files.

## Linux qualification

All ten file and `.text` extents matched the retained Linux table. The normal source-built and supplied-file routes independently measured the five unstripped products. [Source pins, all ten measurements and media witnesses](qualification.json)

| Application role | Revision | ELF file bytes | `.text` bytes |
|---|---|---:|---:|
| before-flip | `58450412c` | 21,167,936 | 14,772,906 |
| hflip | `9e5bd7eff` | 21,168,080 | 14,773,674 |
| video-parent | `3c591e1cf` | 21,168,080 | 14,773,674 |
| two-stream | `b9d23b1ee` | 21,172,408 | 14,775,402 |
| duration | `00f9b0215` | 21,172,448 | 14,775,578 |

Each application issued 44 exports in 92 recorded commands. The rebuilt hflip and video-parent executables were byte-identical. The source-host archive preserves all five executables, their actual link arguments, both independent FFmpeg tools, both nativeC issuers and the 12 callback archives. The historical table preserves file and section extents for the earlier programs.

The original video-first-EOF fixture contains four 96×64 pictures and 20,113 mono PCM samples. Thirteen application output histories matched the stock compressed packet payloads, packet order and timing, decoded planes and applicable PCM bytes. The two-stream revision omitted the stdout Matroska duration. Its repair wrote the stock value of 419 ticks at one millisecond per tick.

The release and reconstruction used Linux x86-64 with glibc 2.39. The fresh tools were Ubuntu Clang 18.1.3, GNU ld 2.42 and NASM 2.16.01. Both recorded configure sequences and code-generation flags matched after normalizing the two checked include-directory paths. The independent preliminary stock SDK omitted the explicit PIC option and produced the same graded media results.
