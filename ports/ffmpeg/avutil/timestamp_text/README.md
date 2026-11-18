# Timestamp text

The public FFmpeg function av_ts_make_time_string2 formats a timestamp in seconds for a rational time base. Its pointer-taking inline wrapper and av_ts2timestr macro use the same implementation. FFmpeg calls it when printing packet, frame and muxer timestamps.

Surface chooses the precision, handles the missing timestamp, and trims the fixed-point result in place. The C adapter supplies the operating system's locale-aware snprintf and returns the original buffer. The native expression that selects printf's integer precision compiles with the configured FFmpeg translation unit. This preserves its floating-point exception behavior for zero and nonfinite times. Trimming observes the platform's plain-char order, which matters for locales with multibyte decimal separators.

Enable the replacement with --enable-libvive-timestamp. Compare two configured builds with the public API client and the registered diagnostic path.

    python3 ports/ffmpeg/avutil/timestamp_text/check.py \
      --stock /path/to/stock --vive /path/to/checked \
      --library /path/to/libvive_timestamp.a --work /tmp/vive-timestamp

The test covers missing and negative timestamps, zero-denominator time bases, subsecond precision, output truncation and all four rounding modes. It records the installed numeric locales that actually ran.

On M5 Max, Apple Clang’s float-cast-overflow sanitizer changes an incidental exception flag in the stock implementation. The checked and stock functions returned identical buffers and errno in 2,704 instrumented calls. The checked implementation retained FE_INVALID on 864 calls where instrumentation suppressed the stock conversion. Release builds, strict floating builds and AddressSanitizer alone matched all recorded flags on this host.
