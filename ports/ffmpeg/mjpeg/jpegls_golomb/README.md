# JPEG-LS Golomb coding

The original FFmpeg JPEG-LS decoder and encoder use the same checked Rice parameter in regular mode and after a run. The Vive procedure finds the first shift at which the scaled observation count reaches the target, using two leading-zero counts and a final comparison. Regular decoding reverses the lossless bias mapping before FFmpeg updates the context. Regular encoding normalizes the signed prediction error and emits the corresponding Golomb code.

FFmpeg owns both bit cursors and the surrounding adaptive context.

Use `build.py stock` and `build.py vive` with the same FFmpeg n8.1.1 archive and compiler. The selected original translation units import the two routines that they use. With `--local-exports`, the procedure bodies compile directly into both callers. `golomb_check.c` takes the generated archive or the three exported C files and checks both parameter selection and signed error round-trips. `controls.py` relinks the original codec after changing the order rounding or the lossless bias decision.

All three full builds matched stock for 31 original decodes, 12 encodes and 56 default or strict truncated invocations. The 12 compressed outputs total 813,751 bytes. CharLS decoded them independently to 1,769,472 bytes. Each profile passed all six upstream JPEG-LS FATE cases. The standalone builds include this provider only, so each retained the four native sample-interleaved RGB differences. The separate sample-row provider fixes those streams. [Functional results](linux.json)

On four original streams, Clang caller-local Vive used 0.888–0.972 times the native resident decoder CPU and 0.919–0.986 times the native full-command CPU. Each of the eight cells admitted 36 groups, with all six arm orders represented equally. The external archive ranged from 0.944 to 1.230 times native resident CPU. [Paired results](timing.json) · [All measured groups](timing.tsv)
