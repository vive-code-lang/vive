# AV1 decoding through VAAPI

FFmpeg registers `av1_vaapi` when the installed libva SDK exposes the AV1 picture parameters. The combined build checks native VAAPI support for both binaries. To select this provider in an individual FFmpeg build, enable `--enable-vaapi --enable-hwaccel=av1_vaapi --enable-libvive-av1-vaapi` with the checked archive and headers on the compiler and linker search paths.

[Picture preparation](picture.vive) selects separate display and prediction surfaces for film grain, resolves cached references, clips segment features and packs the filter, warp and tile fields. [Submission](submission.vive) manages the eight references, submits tile groups, and preserves the decoder state across allocation and driver failures. The [C adapter](av1_va_host.h) projects FFmpeg's types onto the installed libva ABI and calls its platform services.

AV1 permits 64 tile columns or rows. Libva stores only 63 widths and heights because the final extent follows from the picture dimensions. FFmpeg 8.1.1 writes element 63 on these inputs. Surface fills the stored entries and preserves the full tile count. [Libva's picture definition](https://github.com/intel/libva/blob/2.20.0/va/va_dec_av1.h#L389-L398)

## Compare driver submissions

Use an FFmpeg 8.1.1 build with the AV1 parser, CBS reader, FFprobe and the IVF and AV1 demuxers. Supply the headers for the libva version under test and the directory containing the generated Vive archive.

```sh
python3 ports/ffmpeg/av1/vaapi/check.py --stock "$STOCK" --link "$VIVE_LINK" \
  --va-include "$VA_INCLUDE" --work /tmp/av1-va-capture \
  --samples "$FATE/av1" --vectors "$FATE/av1-test-vectors"
```

The test compares the registered stock and Vive accelerators on parsed media and synthetic reference, allocation and driver-failure histories. It compares each declared VA picture and slice field, including reserved fields, as well as compressed tile bytes. For a 64-tile grid it compares the checked implementation with an independently bounded native oracle and reproduces the original write under UBSan. Pass `--grid FILE` to test a recording with 64 columns or 64 rows. On Linux, `--ubsan-library FILE` can select the installed GCC bounds sanitizer when Clang ships without its own runtime.

## Compare decoded pixels

Build the same public libavcodec client against each FFmpeg build, then run both on a render device that advertises AV1 VLD.

```sh
python3 ports/ffmpeg/upstream/hardware_decode.py build "$STOCK" /tmp/va-stock
python3 ports/ffmpeg/upstream/hardware_decode.py build "$VIVE" /tmp/va-vive
python3 ports/ffmpeg/upstream/hardware_decode.py compare \
  --stock /tmp/va-stock --vive /tmp/va-vive --decoder av1 --device-type vaapi \
  --pixel-format vaapi --device /dev/dri/renderD128 \
  --work /tmp/av1-va-pixels "$FATE"/av1/*.ivf "$FATE"/av1/*.obu "$FATE"/av1-test-vectors/*.ivf
```

The client requires VAAPI frames and downloads each frame at its actual size. It compares every output plane and records the exact error and frame prefix when a driver refuses a stream.
