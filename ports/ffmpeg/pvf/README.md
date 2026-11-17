# Portable Voice Format input

The registered demuxer recognizes binary `PVF1`, consumes the full header line through FFmpeg's 32-byte destination, and parses the three signed decimal fields. Surface validates channels, sample rate and depth before requesting a stream. It preserves scanf-style sign handling and narrowing, including adjacent signed fields. The shared PCM reader handles packets and seeks. [Header reader](header.vive) · [Signed decimal conversion](../avutil/scanf_signed.vive) · [PCM codec selection](../pcm/format_id/kind.vive)

Enable `--enable-libvive-pvf`. The common public test checks valid, truncated and malformed files, packet and decoded sample bytes, AVIO short reads, stream allocation failures, seeks and the probe score. Supply vgetty-produced files and independent PCM expectations with `--pvf`.

```sh
python3 ports/ffmpeg/pcm/format/header_check.py /path/to/stock --pvf /path/to/vgetty-fixtures
```

The vendor test uses LDC speech encoded by vgetty's lintopvf and wavtopvf at 8, 16 and 32 bits. For binary 32-bit PVF, FFmpeg and libsndfile interpret each big-endian word as signed PCM32. vgetty's own pvftolin preserves its internal signal scale. The two waveforms differ when a producer writes samples below the full signed-32 range. Text `PVF2` inputs remain unsupported by the FFmpeg registration. [vgetty tools](https://github.com/Distrotech/mgetty/tree/969e2fa63635868665ffda9466774795e2b6fd61/voice/pvftools) · [LDC source files](https://github.com/robd003/sph2pipe/tree/4488d68d6761f02659bc56e90d3635773255f8a6/test)

Mogball authored the first registered PVF input at `0460f2d57`. FFmpeg's original demuxer is copyright Paul B Mahol and retains its LGPL terms.
