# Codec contexts and option classes

The Surface context allocator applies defaults for the codec’s media type, installs packet and frame callbacks, initializes private options and applies codec-specific overrides in order. The release path detaches the caller’s pointer before closing the codec. A buffer destructor can free that same owner or publish a replacement during shutdown. If a codec-specific string default cannot be allocated, initialization releases the partly constructed context and returns a null pointer.

The context and subtitle catalogs preserve option order, duplicate names, nullable help, native field offsets, and the integer or binary64 default and range. Their C projection supplies the stable AVClass and AVOption addresses needed by FFmpeg’s public ABI. Snow’s two comparison options appear when its encoder is enabled.

Register the provider with `--enable-libvive-codec-options`. Run the public client through `ports/ffmpeg/avutil/compare_client.py` against the two registered builds. It enumerates both classes and every configured codec, compares option reads and callback addresses, and exercises private defaults across all media types. Its `refused`, `reenter` and `replace` arguments exercise allocator refusal and synchronous AVBuffer destructors separately.
