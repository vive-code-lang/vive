# CAF metadata input

The registered `windows-early` CAF contains a 40,000-byte key and a 46,000-byte value. This case consumes each field through two 32-KiB AVIO windows, publishing 31 or 1,023 bytes plus a terminator. The original process includes stream open and dictionary handling. [Retained reader](../format_shared/archive/caf_info.vive)
