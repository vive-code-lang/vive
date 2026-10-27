# Registered packet filters on Linux

This 2026-10-27 qualification covers the registered `chomp` and `dump_extradata`
(CLI `dump_extra`) callbacks in public Vive source and Core compiler
`dc277de0723a42f1b7887ef1f870e54c617e58e4`, against FFmpeg 8.1.1 revision
`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The port owner ran the matched
stock, checked and diagnostic builds on Linux x86-64 with Clang 18.1.3.

| Registration | Checked source | Observed behavior |
| --- | --- | --- |
| `chomp` | `bsf_chomp` and `bsf_filter_chomp` | Trailing zero removal, retained packet properties, refusal and one-time release. |
| `dump_extradata` / `dump_extra` | `bsf_prefix`, `bsf_prepend` and `bsf_filter_dump` | Key/all-packet modes, existing-prefix reuse, rewritten output, allocation/property-copy refusal and cleanup. |

Both callbacks delegate packet policy to [packet.vive](../../bsf/packet.vive)
and ownership transitions to [custody.vive](../../bsf/custody.vive). The
[registered patch](../../bsf/ffmpeg.patch) retains FFmpeg's registry, AVOptions
and scheduler. The [native adapter](../../bsf/packet_io.h) supplies packet
acquisition, allocation, property copying and release through FFmpeg's APIs.
These two qualified Linux registrations do not change the older global
inventory's revision, denominator or source-ownership classification.

The unchanged public packet checker passed 612 layouts in each of three
modes, three refusal controls and eight file/pipe commands. The acceptance
record adds 27 lifecycle observations and six custody paths. The diagnostic
record contains nine custody paths, ten rejected ownership programs and
nonrecovering ASan/UBSan checks. Changing only the checked chomp source changed
the observed output from `61` to `610000`; changing the dump policy also changed
the actual registered callback's output. These are owner-executed results on
the stated source, not a run of a later combined compiler.

- [Packet API, refusals and file/pipe results](basic.json)
- [Lifecycle, source interventions and caller imports](acceptance-candidate.json)
- [Custody events, rejected programs and sanitizer results](custody-candidate.json)
- [Two-role inventory and source references](inventory.json)

The fixture correction at `c1591bb0395d72f7425c684b06e995ff93bf4329`
changes only `ports/ffmpeg/bsf/custody_check.py`: copied sources resolve their
`movsub.vive` import, and the rejection/import checks use the packet ownership
forms already shipped. Production files are unchanged. The pinned upstream
FATE fragments contain no standalone recipe naming either filter; the AVBSF
and real file/pipe checks provide the direct evidence here. Broader FFmpeg
roles, platforms, performance and the full FATE gate remain separate.

Build `nativeC` at the source revision above, then build stock and checked
FFmpeg with [build.py](../../bsf/build.py), adding `--test-hooks` for the
diagnostic build. Run [check.py](../../bsf/check.py),
[acceptance/check.py](../../bsf/acceptance/check.py) and the corrected
[custody_check.py](../../bsf/custody_check.py) against those builds. The
file/pipe probes also need a stock FFmpeg with its MPEG-4 encoder enabled.

