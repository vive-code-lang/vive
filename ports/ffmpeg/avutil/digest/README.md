# Generic digests and HMAC

FFmpeg’s public hash API selects between 15 algorithms. Surface owns the names, widths, case-insensitive lookup, state lifetime, checksum initialization and final representations. The C API returns a static name from the same checked table used by lookup. MD5, Murmur3, RIPEMD, SHA, SHA512, CRC32 and Adler32 expose their existing libavutil entry points to the shared digest engine. Their individual providers own block compression.

The HMAC API uses that engine for its six public algorithms. Surface handles key reduction, inner and outer pads, streaming updates, output capacity and finalization. The single-call C entry sequences the same public init/update/final calls, allowing the key, input and destination to share storage.

The generic hash client compares all 15 algorithms over empty, split and block-boundary inputs. It checks binary padding, every small hexadecimal or Base64 output capacity, null-state cleanup and allocation refusal. Zero-capacity Base64 output performs no write. The pinned C implementation writes a nul byte before the supplied destination in that case.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/digest/hash_public.c \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-hash
make -C "$BUILD/vive" fate-hash fate-hmac
```
