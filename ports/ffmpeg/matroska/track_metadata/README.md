# Matroska track metadata

Surface interprets ARIB caption profiles, exact WebVTT stream roles and BlockAdditionMapping entries in the registered Matroska demuxer. Dolby Vision mappings pass their configuration to the shared ISO configuration reader. FFmpeg retains its stream and side-data ownership.

Run `check.py --stock STOCK --checked CHECKED --work DIR --report REPORT`. Add `--samples fate-suite/mkv` for upstream Dolby Vision, VP9 HDR10+ and compressed subtitle media. The M5 reader matched 90 public file and pipe reads, including strict mapping refusals. All 4,948 direct native callback inputs agreed on return codes, profile and disposition, remaining private bytes, log level and message, and published side-data bytes at release and under AddressSanitizer/UndefinedBehaviorSanitizer.
