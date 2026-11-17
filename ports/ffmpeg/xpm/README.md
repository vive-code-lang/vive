# XPM image decoder

Configure FFmpeg with `--enable-libvive-xpm` to use the checked XPM decoder. Surface finds the XPM signature, scans the C-style comments and quoted records, parses the dimensions and palette, and writes the BGRA rows. The native adapter borrows the active bytes of each frame row and manages FFmpeg's padded packet copy and persistent color table. The 141 case-insensitive color names and RGB values come from FFmpeg 8.1.1.

Run `python3 ports/ffmpeg/xpm/check.py --stock STOCK_BUILD --vive CHECKED_BUILD` to compare registered return codes, diagnostics, dimensions, allocator calls and complete decoded frames. You can append XPM filenames. The cases exercise every named color, the four hexadecimal color forms, signed strides, skipped frames, allocation failure, malformed text, and palette reuse across successful and refused frames.
