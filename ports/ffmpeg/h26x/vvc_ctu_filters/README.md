# VVC coding-tree loop-filter parameters

The decoder parses sample-adaptive offsets, adaptive loop filter selection, cross-component filter indices, and deblocking offsets before the coding tree. `sao.vive` decides when a neighbor supplies the offsets and derives signed per-band or per-edge values. `alf.vive` selects the filter indices and binds the current slice's deblocking parameters. The decoder passes views of its actual records and their ABI field offsets without repacking them.

Build stock and Vive with `python3 build.py {stock,vive} --archive ffmpeg.tar.gz --out OUT`. Run `python3 check.py OUT/stock OUT/vive` to compare every affected field, untouched neighbors, and the entire CABAC bin sequence across fresh, inherited and disabled filters. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` to check the decoded frames.
