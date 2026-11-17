# VVC coding-unit syntax

The checked unit driver claims and links each coding unit, records its position, decodes its prediction mode, and runs the matching intra, palette, IBC or inter parser. It selects coded or skipped transforms, handles subblock transform syntax, and publishes the maps the next unit can consult. FFmpeg supplies the pooled objects, decoded CABAC bins and adjacent parser calls.

Build `python3 build.py {stock,vive} --archive ffmpeg.tar.gz --out OUT`. `python3 check.py OUT/stock OUT/vive` compares predicted modes, both raster maps and each consumed syntax bin against pinned FFmpeg. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` to check complete decoded frames.
