# AVOption arrays

The Surface implementation owns array text parsing and escaping, typed reads and writes, removal, replacement, and deep copying. FFmpeg supplies the field layouts, allocator and scalar option conversions. A typed insertion first copies the input elements, so a caller can insert from the same array. Removing elements keeps the original values if allocating the smaller array fails. A shallow context copy can share a custom channel map with its source. Copying detaches that map before FFmpeg initializes the destination.

The package uses the [binary-array element layout repair](../option_string/binary-array-layout.patch). The ordinary FFmpeg build switch is `--enable-libvive-opt-arrays`. The array option and string parser providers share the plain-data type classifier when both are enabled.

Run `make fate-opt` in a configured FFmpeg build. Link [lifecycle.c](lifecycle.c) against that build’s libavutil and provider archives. Its ordinary invocation exercises the public API on both stock and Vive builds. Pass `ownership` on the Vive build for shallow custom maps, self-copy and allocation failures. The [binary array client](../option_string/binary_array.c) covers pointer-and-length elements.
