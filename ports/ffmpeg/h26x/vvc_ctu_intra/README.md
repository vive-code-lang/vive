# VVC intra coding-unit syntax

`modes.vive` decodes luma and chroma prediction choices, including BDPCM, multiple reference lines, subpartitions, direct matrix prediction and cross-component linear models. `angles.vive` derives the five most probable directions and selects a mode from their complement. `transforms.vive` chooses the low-frequency and multiple-transform indices using the actual coded transform units.

Build both modes with `python3 build.py {stock,vive} --archive ffmpeg.tar.gz --out OUT`. `python3 check.py OUT/stock OUT/vive` compares the checked selections with FFmpeg's original static functions and records which transform-index bins each consumes. `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` checks complete encoded streams.
