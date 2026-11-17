# Codec lifecycle

The Surface open procedure binds a codec, applies options, checks dimensions and audio configuration, initializes threads and private state, and releases partially acquired state on failure. Decoders derive a missing bitrate from the codec’s sample width when possible. The callback lock covers initialization for codecs that declare their initializer non-thread-safe.

The state module implements frame delivery, flush, subtitle ownership and shutdown. A failed initializer runs its close callback when the codec requests cleanup. Closing an initialized decoder also releases its pending frames, packets, pools, side data and device references.

Register with `--enable-libvive-codec-lifecycle`. The public client opens, receives, closes and reopens every configured codec. It compares dictionary mutations, allocator refusal, partial initialization, callback counts, rejected media settings and subtitle cleanup. Its `unopened-flush`, `experimental` and `partial-subtitle` modes exercise individual failure paths.
