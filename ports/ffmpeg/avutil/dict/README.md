# AVDictionary

`--enable-libvive-dict` runs all nine public dictionary operations in the
original `libavutil/dict.c` through Surface. Callers still borrow pointers
into FFmpeg's entry array. Replacement moves the last entry into the erased
slot and appends the new entry at the end. Lookup handles case folding,
prefix matching, duplicate keys and continuation from a previous entry.

`storage.vive` uses an owning resource for each incoming key and value.
They are either installed in the array or released on refusal. Copying treats
the source as borrowed and reopens entries by index when a self-copy can grow
the allocation. `text.vive` handles parsing and serialization with the public
tokenizer and AVBPrint APIs. The native adapter exposes their C handles and
FFmpeg's allocator.

The lookup, storage and integer workers come from `ports/ffmpeg/avutil/dict`
at retained Git revision `a8a2e0dd3acf11e9aec66296d569c1103a82d1f4`.
The current logical Surface modules emit byte-identical C for its nine export
roots. The text workers use the public tokenizer and the native entry layout
directly.

Run `make fate-dict` in each FFmpeg build. The public differential compares
lookups and iteration on each host. On Linux it also uses ELF linker wrapping
to run protected-page key comparisons, allocation failures, ownership transfers
and traced text parsing. Give the checked static archives needed by the build.

```sh
python3 ports/ffmpeg/avutil/dict/check.py --stock "$B/stock" --vive "$B/vive" \
  --work "$B/dict-check" --library "$B/link/libvive_dict.a"
```
