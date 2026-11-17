# VVC intra prediction

`predict.vive` chooses a prediction for each coded intra block and component. It uses the shared VVC mode derivation, unpacks the matrix-prediction mode, gathers reference edges, and calls the registered matrix, planar, DC, directional or angular worker. It applies position-dependent prediction combination to the four spatial modes that need a separate pass.

`filter.vive` implements that final pass and the reference-edge smoothing shared with edge preparation. Both operate on borrowed frame and edge samples at their native depths. The frame view keeps the signed row stride, including for bottom-up planes.

The C boundary borrows the FFmpeg frame, builds stack-local edge storage, and invokes the selected DSP entry. The original and checked edge constructors and terminal predictors can be tested independently through that interface.

Build both configurations with `python3 build.py {stock,vive} --archive FFmpeg-8.1.1.tar.gz --out OUT`. Run `python3 check.py OUT/stock OUT/vive` to compare complete guarded planes on the original FFmpeg callback and the checked callback. `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` runs the decoded-frame references.
