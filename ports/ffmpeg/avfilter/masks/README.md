# Synchronized video masks

`threshold`, `maskedthreshold`, `maskedclamp`, `maskedmerge`, `maskedmin` and `maskedmax` share one Surface frame transaction. It borrows synchronized inputs, clones the first frame when the timeline disables the effect, or allocates an output, partitions its planes into slices and forwards it with the framesync timestamp. Unselected planes follow each filter’s original input-selection rule. [Frame ownership and slice geometry](frames.vive)

The row worker implements sample selection, difference limits and weighted blending on native-endian 8-, 16- and 32-bit samples. For floating blends the checked loop supplies the full contiguous row to Clang, which preserves the host’s native evaluation of signed zero and competing NaN payloads in the vector prefix and scalar tail. [Pixel operations](pixels.vive)

The registration adapter borrows rows from FFmpeg’s AVFrames, schedules its slice threads and performs its allocations and reference operations. Run `python3 ports/ffmpeg/avfilter/masks/check.py STOCK/ffmpeg CHECKED/ffmpeg --float-flags` to compare 54 registered graphs, then exercise the floating-point exception flags and output words under four rounding modes. Both builds must include all six filters. [Build option](../../upstream/packages/video_masks.py)
