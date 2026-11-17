# XBM image codec

Configure FFmpeg with `--enable-libvive-xbm` to register the checked XBM encoder and decoder. Surface reads X10 and X11 text, reverses the wire bit order, and writes FFmpeg's C-array spelling. The encoder wraps long output lines after 84 data bytes. Both callbacks borrow the active bytes of each signed-stride image row. FFmpeg supplies frame and packet storage, applies its dimension limits, and reports native errors.

Run `python3 ports/ffmpeg/xbm/check.py --stock STOCK_BUILD --vive CHECKED_BUILD --samples FATE_SAMPLES/xbm` to compare exact packets, active frame bytes, dimensions, return codes, allocation calls and malformed-data diagnostics. `make -C CHECKED_BUILD fate-xbm SAMPLES=FATE_SAMPLES` runs FFmpeg's independent X10 and X11 frame-CRC checks.
