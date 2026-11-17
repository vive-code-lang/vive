# Pixel block differences

FFmpeg's `mpdecimate` compares 8×8 blocks when deciding whether to drop a frame. `deshake` compares 16×16 blocks to estimate motion. Configure `--enable-libvive-pixelutils` to use the [Surface block kernel](sad.vive) through the public `av_pixelutils_get_sad_fn` interface. It covers square byte blocks from 2×2 through 32×32 and accepts signed strides. A build with pixel utilities disabled retains FFmpeg's diagnostic and returns a null callback.

The selector preserves the stable callback identities chosen for each alignment and CPU-feature class. The kernels use checked, fixed-width byte loops. Clang compiles the arithmetic for the build's target.

Use `make fate-pixelutils` and compare the public callback matrix against a stock build:

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/pixelutils/check.c --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-pixelutils
```
