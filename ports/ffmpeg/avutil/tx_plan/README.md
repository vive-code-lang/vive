# AVTX planning and permutation maps

FFmpeg uses the same transform planner for complex FFT, MDCT, RDFT and three real transforms across float, double and integer samples. A codelet declares which factors, lengths, buffer layouts, CPU features and directions it accepts. The [selection policy](plan.vive) checks those declarations and ranks the candidates. The numeric workers live separately from selection. FFmpeg still owns candidate storage, callback dispatch and context lifetime here.

The [map provider](../tx_maps/maps.vive) builds the permutations shared by portable and SIMD codelets. It handles prime-factor and Chinese-remainder maps, split-radix and parity layouts, permutation inversion and in-place cycle starts. The API preserves the ordered cycle list, scatter/gather direction, failed allocation and all other words in the caller's table.

Run the [map client](../tx_maps/registered.c), [transform client](../tx_maps/public.c) and [selection client](selection.c) against both configured products. The first compares private map outputs and errors. The second uses the public callbacks and compares output and mutable input buffers. The third records decomposition priorities through their resulting factor order and recursively records selected codelets, flags and map directions. Odd-length MDCTs are excluded by FFmpeg's public API.

```sh
make -C "$BUILD/vive" tests/checkasm/checkasm
"$BUILD/vive/tests/checkasm/checkasm" --test=av_tx
```
