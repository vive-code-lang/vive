# Choose a native benchmark

Choose a guide by the operation you want to measure. Each guide identifies the inputs, the work inside the timer and the result checked by the driver. Follow the [suite guide](../README.md) for setup, comparison and replay.

| Question | Case or fixture guide |
| --- | --- |
| How does run length affect compaction? | [Copy a word buffer and compact adjacent runs](core/optimizer/compact/README.md) |
| Where does a checked byte loop stop? | [Byte addition, range sums and CRC32](core/optimizer/opt_support/README.md) |
| Does packing two constant results speed up a decoder? | [Pixel layouts on repeated and mixed tags](core/optimizer/pixel_format/README.md) |
| How much does a table lookup cost per cell across short and wide rows? | [Padded and packed byte-indexed tables](stdlib/bytes/std_lookup_rows/README.md) |
| When does packing a two-output floating-point row pay off? | [Split quotient and numerator](core/optimizer/split_ratio/README.md) |
| Should a loop over wide records group inputs by column? | [Eight-field dot products](core/optimizer/channel_dot_difference/README.md) |
| How much does a checked signed conversion cost per row? | [Signed integers to binary32](core/optimizer/signed_row/README.md) |
| Can a reduction ignore NaNs and still vectorize? | [Minimum and maximum of a packed binary32 row](stdlib/primitives/number_peak/README.md) |
| What does a collection operation cost over its lifetime? | [Hash table growth, reservation and iteration](stdlib/hash/std_hash_common/README.md) · [Ordered map split and append](stdlib/ordered/std_btree_borrowed/README.md) · [Retain entries in an ordered map or set](stdlib/ordered/std_btree_retain_region/README.md) |
| How much does filling a reserved or initialized span cost? | [Fill a vector of pairs](stdlib/vectors/std_vector_fill/README.md) |
| Which part of moving words dominates? | [Wrapped deque phases](stdlib/queues/std_queue_wrap_phases/README.md) · [Swap or copy overlapping ranges](stdlib/slices/std_slice_ranges_word/README.md) · [Slice fixtures and checks](stdlib/slices/std_slice_common/README.md) |
| How much does DefraDB spend encoding a field or hashing a block? | [Write two genesis field blocks](ports/defradb/db_lww_field/README.md) · [Hash an encoded parent block](ports/defradb/db_block_sha256/README.md) · [DAG-CBOR bytes and shared view checks](ports/defradb/db_cbor_head/README.md) |
| What does a database lookup or storage primitive do? | [Compare document IDs with different common prefixes](stdlib/primitives/key_compare/README.md) · [Test index order with or without packing](ports/defradb/db_ordering/README.md) · [Expand overlapping LZ4 matches](ports/defradb/db_regolith_match/README.md) |
| How can I replay work from encoded media? | [Read WavPack residual bits](ports/ffmpeg/audio/wavpack/README.md) · [Scan H.264 NAL units](ports/ffmpeg/formats/format_nal/README.md) · [Queue captured Matroska packets](ports/ffmpeg/formats/mkv_shared/README.md) |
| How much work happens per image row or pixel? | [Reconstruct PNG scanlines](ports/ffmpeg/video/png/README.md) · [Transpose padded RGBA](ports/ffmpeg/video/transpose/README.md) · [Convert planar bands](ports/ffmpeg/swscale/video_swscale_planar/README.md) |
| Where do the expected pixels come from? | [Video fixtures and range checks](ports/ffmpeg/video/video_common/README.md) · [Swscale input and reference bands](ports/ffmpeg/swscale/video_swscale_common/README.md) |

To find a selector, run `./benchmarks/bench list` from the repository root for the maintained selection or `./benchmarks/bench list '*'` for the full native catalog. Each row gives the unit and the amount of work per call. The workload's `case.toml` identifies its source, shapes and evidence. For a compiler, service or application measurement, use the [scoped studies](../README.md#scoped-studies).
