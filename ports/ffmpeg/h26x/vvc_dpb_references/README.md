# VVC decoded reference lists

[Slice and frame list construction](lists.vive) binds each CTB in a slice to its
reference lists, resolves short- and long-term pictures in decode order, marks
the decoded-picture buffer and selects a collocated picture for motion
prediction. A failed slice leaves the prefix it had constructed. The frame
entry point releases newly unused pictures on either exit.

The bitstream numbers **long-term occurrences** independently of the positions of
short-term entries. Both inline and header-carried POCs use that dense index.
[The POC arithmetic](poc.vive) accumulates short-term deltas separately from
long-term MSB cycles. A full POC equal to the current picture is invalid. With
only an LSB, an older picture may legitimately have the same low bits. Lookup
omits the current picture and continues through the buffer. This matches the
[upstream correction](https://github.com/FFmpeg/FFmpeg/commit/2b3609ab615065700939426509bea08779bcd681)
and its [30-frame FATE case](https://github.com/FFmpeg/FFmpeg/commit/7523428c26bdb0b2302303534be591fe73178ab6). Candidates share [the checked scaling rule](../vvc_resampling/geometry.vive)
with reference-picture resampling. FFmpeg owns its frame storage, allocation,
logging and the native object fields the adapter projects. FFmpeg 8.1.1 reports
inter-layer references as unsupported; this entry point preserves its error.

Run `python3 ports/ffmpeg/h26x/vvc_dpb_references/check.py STOCK CORRECTED_NATIVE
CHECKED SAMPLES`. Two interleaved short- and long-term references are read from
real CBS wire syntax before the decoder builds L0 and L1. The checks cover
wide POCs, picture and slice headers, scaling, recovery, missing or corrupt
references, CTB bindings and cleanup after refusal. The independent FATE
stream with long-term references contains both entry kinds in its lists.
