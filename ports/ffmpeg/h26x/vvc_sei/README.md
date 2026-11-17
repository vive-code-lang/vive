# VVC supplementary metadata

[The Surface decoder](messages.vive) visits the typed records produced by FFmpeg’s coded-bitstream reader. It handles H.274 film grain, decoded-picture hashes, display orientation, content light, frame-field information, ambient viewing conditions, mastering display volume and both forms of user data. Replace and reset retire picture-local metadata while preserving FFmpeg’s common SEI reference lifetimes. [The native adapter](adapter.h) projects FFmpeg structures, allocates references and calls the common SEI service.

Each film-grain message owns a fresh set of characteristics. A malformed component can leave earlier components visible. A missing active sequence parameter set and an invalid orientation are recoverable. An unknown payload ends the current list, and allocation failure propagates to the caller.

```sh
python3 ports/ffmpeg/h26x/vvc_sei/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_sei/build.py vive  --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_sei/check.py "$build/stock" "$build/vive" \
  --vvc "$samples/vvc-conformance/PHSH_B_1.bit"
```

The direct check compares decoder state, reference contents and sharing, return codes and diagnostics across successive calls. The stream check inserts four typed messages before a coded picture, then compares the exported side data and decoded frame checksums. The [picture-hash](../h274_hash/README.md) and [grain-synthesis](../h274/README.md) checks exercise consumers of these records.
