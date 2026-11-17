# Atari AVR input

The registered probe reads the padded `2BIT` prefix and checks the channel and depth fields. The header reader handles the mono/stereo codes, big-endian integers, width-specific signedness mask, sample clock and reserved bytes in the same order as the original AVIO calls. The common PCM code selects the codec ID, reads packets and seeks. [Header reader](header.vive) · [Shared codec selection](../pcm/format_id/kind.vive) · [PCM packets](../pcm/format/README.md)

Enable `--enable-libvive-avr`. Run the independent tests using a configured default FFmpeg 8.1.1 build. Optionally pass the directory containing the eight original Atari demo and game recordings.

```sh
python3 ports/ffmpeg/pcm/format/header_check.py /path/to/stock --atari /path/to/atari-recordings
```

The tests compare stream fields, packet payloads, decoded samples, probe windows, seeks, allocator failures and physically short AVIO reads. The eight original files include INTRO.AVR, M_PLAYER.AVR and six MADTRIS effects. [Original recordings](https://github.com/ggnkua/Atari_ST_Sources/tree/63e0a458f522f4cd47e7941d02e693ad776fe0af) · [Authored edge cases](fixtures.py)

Mogball authored the first registered AVR provider at `470ff73fd`. FFmpeg's original AVR demuxer is copyright Paul B Mahol and retains its LGPL terms.
