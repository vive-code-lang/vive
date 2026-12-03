# Registered MOV audio atoms

Four optional providers implement the ISO MP4 and QuickTime audio fields used by FFmpeg 8.1.1. The MOV demuxer and muxer retain AVIO, atom traversal, native codec IDs, channel-layout ownership and packet indexing. The [package definitions](../../upstream/packages/mov_audio_atoms.py) declare the FFmpeg objects that call each checked export.

| Configure option | Checked Surface procedures |
|---|---|
| `--enable-libvive-chnl` | Read and write ordered or predefined ISO channel layouts, omitted speakers, explicit coordinates and object counts. [Channel layout](../chnl/atom.vive) |
| `--enable-libvive-mp4-pcm` | Read and write `pcmC` codec configuration and `srat` sample-rate overrides. [ISO PCM atoms](../pcm_atoms/atoms.vive) |
| `--enable-libvive-qt-sound` | Read and write QuickTime PCM SoundDescription versions 0, 1 and 2, including packet geometry and binary64 sample rates. [SoundDescription](description.vive) |
| `--enable-libvive-qt-wave` | Read PCM `wave` and `enda` fields and write the nested QuickTime PCM description. Other codecs keep their own upstream wave handlers. [QuickTime wave](../wave/wave.vive) |

The readers use FFmpeg's AVIO semantics at a short field or physical EOF. For a version-2 sample rate outside the representable signed-int range, the adapter performs the same C conversion as stock on the target compiler and architecture.

Run the [public comparison](check.py) against stock and four-option FFmpeg build directories containing the command-line tools and libavformat objects.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/mov/sound/check.py --stock "$STOCK" --checked "$CHECKED"
```

The comparison verifies the 12 registered object imports, complete muxed movies, stream and packet records, decoded PCM, file and pipe input, and malformed descriptions. Each build needs MOV/MP4, the raw PCM demuxers, the listed PCM formats, and the `file` and `pipe` protocols.

The upstream targets `fate-mov-mp4-pcm`, `fate-mov-mp4-pcm-float`, `fate-mov-channel-description` and `fate-acodec-pcm-s16be`, `-s24be`, `-s32be` exercise complete MP4 and QuickTime movie outputs. Use `KEEP_FILES=2` with make to retain their movies.
