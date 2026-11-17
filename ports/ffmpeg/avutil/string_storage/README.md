# libavutil string storage, paths and variadic formatting

`--enable-libvive-avstorage` wires the remaining eight routines in
`avstring.c` for bounded copies, path construction, formatted strings and
case-insensitive replacement. The copy workers observe overlapping input and
output, including changes to the source terminator. The path worker accepts
the FFmpeg build's DOS-path setting. The formatting worker delegates
`vsnprintf`, `va_copy` and allocation to the native ABI. The Surface code
chooses the size, repeats the formatting call and handles errors.

Test the original FFmpeg `fate-avstring` target and run
`check.py STOCK_LIBAVUTIL CHECKED_LIBAVUTIL` for public differential calls.
`format_check.c` exercises the native variadic calling convention with a
read-only `%n` format string.
