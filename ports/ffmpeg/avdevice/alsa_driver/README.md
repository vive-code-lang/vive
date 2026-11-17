# ALSA driver negotiation

Surface owns the ordered ALSA hardware-parameter negotiation, period/buffer
sizing, channel permutation, xrun recovery, resource cleanup, and device-hint
selection. Layout-specific native callback types call one byte-oriented
permutation that also supports packed 24-bit and 64-bit data. Names and
descriptions returned by alsa-lib are released for accepted and rejected hints.

`check.py --stock STOCK --vive CHECKED` opens alsa-lib's null PCM and provides
a synthetic hint list. It checks negotiation and refusal paths, control-clock
recovery, 5.0/5.1/7.1 permutations, byte precision and optional hint fields.
The adjacent ALSA callback suite verifies the registered streams end to end.
