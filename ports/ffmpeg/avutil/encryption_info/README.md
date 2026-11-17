# Packet encryption metadata

The MOV demuxer attaches a Common Encryption scheme, key ID, IV and per-subsample clear/protected byte counts to packets. A stream can also carry a linked list of key-system initialization records (PSSH). [objects.vive](objects.vive) implements both libavutil APIs, including their wire formats, deep copies, partial-allocation cleanup, and 32-bit serialization size limit. [wire.vive](wire.vive) converts between big-endian subsample records and native fields.

The C adapter provides FFmpeg's allocator, typed access to its public records, and bounded views of their data. Initialization records free iteratively. A zero-width key collection leaves the native key-pointer array empty, and an allocation failure frees exactly the keys already allocated.

Run the public differential and upstream encrypted MOV cases against the registered build.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/encryption_info/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/encryption-check"
"$BUILD/encryption-check/check-vive" --key-array-edges
make -C "$BUILD/vive" fate-encryption-info fate-mov-3elist-encrypted fate-mov-frag-encrypted fate-mov-tenc-only-encrypted
```
