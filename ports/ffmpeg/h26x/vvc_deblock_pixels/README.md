# VVC in-loop deblocking

FFmpeg installs two luma filters, two chroma filters and two luma-level readers in `VVCLFDSPContext`. Each pair handles horizontal and vertical edges. The checked workers support 8-, 10- and 12-bit pictures, including bottom-up planes.

- `filter.vive` scales the beta and clipping thresholds per segment. It derives the span to borrow from the original frame and computes the luma level that LADF uses to adjust the deblocking QP.
- `luma.vive` uses boundary curvature to select a weak, short strong or long filter. Long filters handle asymmetric p/q lengths and horizontal coding-tree boundaries.
- `chroma.vive` selects the strong, one-sided or weak chroma filter. Both codecs reuse the H.265/H.266 line filters in `../deblock_lines.vive`.

Build stock and candidate with `python3 build.py {stock,vive} --archive FFmpeg-8.1.1.tar.gz --out OUT`. Run `python3 check.py OUT/stock OUT/vive` to compare every registered slot at portable and native CPU settings, with signed strides, guard bytes and protected sides. Add streams as positional arguments to count checked calls during decoding. `--neutral-ladf PATH` enables zero QP offsets on an input stream, compares its decoded frame digests and exercises both LADF level readers. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for the official decoder corpus.
