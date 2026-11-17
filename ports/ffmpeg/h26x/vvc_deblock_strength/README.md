# VVC deblocking strengths

`ctu.vive` walks the coding and transform units in one coding-tree unit. `edges.vive` derives the luma and chroma transform boundaries and the internal affine/subblock edges. It writes FFmpeg’s strength and maximum filter-length maps in place. Both axes use normal and tangential coordinates. Slice, tile, subpicture and virtual boundaries retain their distinct rules.

`strength.vive` compares motion vectors and reference pictures. Either correspondence of a pair of motion vectors can suppress filtering if both point to matching pictures and differ by fewer than eight units on both axes. Transform residuals, intra prediction, combined prediction, and BDPCM are handled before the motion comparison.

From this directory, run `python3 build.py stock --archive FFmpeg-8.1.1.tar.gz --out OUT` and repeat with `vive` in place of `stock`. Run `python3 check.py OUT/stock OUT/vive` to compare all ten strength and filter-length maps against pinned FFmpeg. The probe compares entries outside the affected blocks, then applies both filter directions and compares every byte of the padded pictures. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for public decoded frames.
