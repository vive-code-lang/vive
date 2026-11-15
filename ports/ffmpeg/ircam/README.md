# Berkeley/IRCAM/CARL sound files

`--enable-libvive-ircam` installs the checked format probe, stream header reader and 1,024-byte output header. The input accepts seven historical magic values.

The probe preserves FFmpeg's distinct scoring rules for the two marker families, including the three-byte prefix that FFmpeg completes with a zero padding byte. The parser reads within the supplied view.

The checked reader selects the byte order, validates the rate and channel count, resolves the wire tag through FFmpeg's existing codec tables, and computes block alignment before publishing a stream. FFmpeg supplies AVIO, stream allocation, codec lookup and the ambient floating-point rounding used by `lrintf`. The native comparison repair also rejects rates that cannot be represented as positive signed stream rates and postpones allocation until the header is valid.

The writer emits the little-endian marker, binary32 sample rate, channel count, codec tag and padding. FFmpeg transports the completed header and writes raw packets. Both inputs share FFmpeg's PCM packet and seek callbacks. Build with the existing `--enable-libvive-pcm-format` to select their checked packet ownership, sizing and seek arithmetic.
