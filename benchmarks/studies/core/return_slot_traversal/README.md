# Checked return-slot traversal

The original checker enumerated argument and local slot lists when validating ordinary returns and propagated refusals. The treatment walks the same declarations directly. This study measures the complete Core compiler command, including source loading, checking, emission or reference evaluation for the selected command.

Run `./benchmarks/bench study core-return-slot-traversal` for two balanced orders of the MP3 and Matroska exports on the two cold-built compilers. Pass `-- --profile original` for all 28 commands, four compiler roles and 24 balanced orders. Pass `-- --history-only` to regrade the original 2,688 process records. The shared runner accepts `--cache` for prepared compilers and `--artifacts` for command outputs.

The measured stock source is `04579d25a`. The release comparison used `f9b97e41e`, which composed the earlier `133ab6e96` change onto that stock. The source recipe restores stock and the earlier seed `1b918b884` from public Git and applies the measured seven-line change to `core/Vive/Values/Check.lean`. Each role builds the real `vive` and `nativeC` command. The seeded and clean builds retain their separate source roles.

The original MP3 and Matroska elapsed estimate was −1.23% with a 95% block interval of [−1.59%, −0.87%]. The fresh Xeon Platinum 8573C replay measured −1.71% [−2.02%, −1.43%]. Its same-source stock and release intervals both crossed zero. The full fresh clock took 41.426 seconds and the eight-child default took 0.152 seconds, excluding compilation and output qualification.

The historical records preserve all 42 reported panels and three contrasts per panel. The fresh Linux receipt records the source build states, eight executable lengths, 112 full command qualifications and all 2,688 elapsed records. The four stock executable lengths and four selected executable lengths match their historical counterparts. The original evidence separately counted compiler instructions and measured the generated checker C and its object text. Those observations retain their own boundaries.
