# Linear least squares

FFmpeg’s audio encoders train a linear predictor by accumulating sample products, factoring the covariance matrix and evaluating the resulting coefficients. `model.vive` initializes `LLSModel` and implements its training and prediction callbacks. `factor.vive` performs Cholesky factorization, forward and backward substitution, and variance calculation from the caller’s threshold and minimum order. The public model and the FLAC encoder’s compact workspace share this solver. Each caller supplies its array offsets and row strides.

The selected callback determines which covariance cells receive products, whether products and additions round separately, and how to sum a prediction. The checked x86 workers retain the input lanes that FFmpeg loads together, including initialized padding. RISC-V uses its vector instructions where the reduction order or tail values depend on the implementation. The scalar path uses the same build-level rounding information as the LPC encoder. The C adapter supplies the public struct, typed function pointers and the CPU features observed when the model opens.

`check.c` compares the complete covariance, coefficient and variance arrays, the prediction for every model order, and the caller’s floating-point exception flags. The cases cover all four rounding modes, minimum orders that skip part or all of the backward solve, and input rows that alias the covariance matrix. FFmpeg also ships `libavutil/tests/lls.c`, which trains a model and prints its predictions.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/lls/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-lls-check
```
