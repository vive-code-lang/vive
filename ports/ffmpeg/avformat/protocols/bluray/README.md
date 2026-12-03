# Blu-ray URLs

Surface checks reported disc capabilities, selects the longest eligible
playlist when none is given, configures angle and chapter, and implements
seeking and EOF. The adapter calls libbluray for disc access and navigation.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-bluray` in the candidate for [`libavformat/bluray.c`](ffmpeg.patch).

Set `WORK` to a fresh scratch directory and `TSMUXER` to the tsMuxeR executable. Use `python3 ports/ffmpeg/avformat/protocols/bluray/disc.py "$WORK" --ffmpeg "$OUT/stock/ffmpeg" --tsmuxer "$TSMUXER"` to author two unencrypted
BDMV titles with distinct lengths and chapter marks. Run
`python3 ports/ffmpeg/avformat/protocols/bluray/check.py "$OUT" --disc "$WORK/disc"` against registered stock and checked FFmpeg
builds. The test compares complete FFmpeg copies of both titles with reads
through libbluray itself, and compares relative and end-relative seeks with the
native disc cursor. The upstream URL passes both offsets to an absolute seek.
