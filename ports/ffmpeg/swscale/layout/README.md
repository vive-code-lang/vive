# Pixel layout conversion

The layout workers convert wide RGB channels between packed and planar storage, pack X2RGB10 and X2BGR10, move planar YUV into P010 or P016, average NV24/NV42 chroma and swap 16- or 32-bit sample byte order.

[depth.vive](depth.vive) handles independent plane windows. When source and destination share bytes, [ordered.vive](ordered.vive) keeps FFmpeg’s observable load and store order. Reading a packed 10-bit pixel captures all three channels before any plane write. A planar-to-packed 16-bit conversion reads each channel immediately before writing it. The [chroma worker](chroma_alias.vive) also preserves the AArch64 vector group order.

Raw images supply visible rows and the space between them. Frame-backed calls also expose the actual allocation extent. Endian conversion preserves full pitch padding wherever both planes supply complete words, including when either pitch is negative. The NV24 converter uses a physically adjacent extra row on AArch64 when that row is supplied.

Use [check.py](check.py) for whole frame-backed images, [alias_check.py](alias_check.py) for high-depth overlapping planes, [swap_check.py](swap_check.py) for endian tails, and [check_chroma.py](check_chroma.py) for subsampled chroma. Each accepts `--stock`, `--vive` and `--link` for separately built FFmpeg 8.1.1 libraries and the checked archive directory.
