# Matroska track reader

The Matroska demuxer admits declared track types, validates sample rates and cropping, derives frame duration and track time bases, and publishes streams, dispositions and codec data from Surface. Format-specific audio and video setup are separate calls. The native boundary exposes FFmpeg’s owned stream, dictionary, rational and codec tables.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/tracks/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/tracks" --report "$WORK/tracks.json"
```

The cases cover malformed track declarations, strict crop checks, calculated frame rates, WebVTT dispositions, ARIB metadata and clock limits on file and pipe inputs.

On M5, 1,688 direct reads through the original translation unit matched stream state, decisions, codec metadata, timing and floating-point flags. Sanitizers matched 1,684 defined inputs. All 50 focused file and pipe reads and the upstream FLAC channel-mapping, ProRes zlib/bzip2, WavPack and LZO FATE cases passed through this provider.
