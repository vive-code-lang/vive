# CAF metadata input

The registered `windows-early` CAF contains a 40,000-byte key and a 46,000-byte value. This case consumes each field through two 32-KiB AVIO windows, publishing 31 or 1,023 bytes plus a terminator. The original process includes stream open and dictionary handling. [Retained reader](../format_shared/archive/caf_info.vive)

Each arm reads through the final NUL even after filling the destination. The checked Core procedure tests one byte at a time and conditionally copies it. The C++ control uses libc `memchr` to locate the NUL, then copies the retained prefix in bulk. Rust uses a slice search followed by a bounded copy. The checked workers emitted by `b5df8260c` and `c6014b6e7` contain the same search loop. The long-key profile magnifies the cost of scanning the remaining 39,969 nonzero bytes after retaining the first 31.
