# MPEG-4 video and PCM audio in one Matroska output

This profile selects the first video and audio tracks of one Matroska input. It re-encodes progressive, limited-range YUV420P video to MPEG-4 with two B pictures and copies mono 48 kHz PCM16 packets unchanged. Both streams run to their own end. The shorter stream cannot terminate the longer one. The initial profile uses natural EOF and a video timeline starting at zero.

The stock oracle uses FFmpeg 8.1.1. It creates three asymmetric inputs, compares copied PCM against the original authored samples and saves both the filled and unfilled packet clocks. The input whose audio starts 73 ms late also places audio at index zero. Each output maps video first. The two-stream comparison checks ordered packet payloads, clocks, stream parameters, decoded video, picture types and decoded PCM. [Stock observations](stock.json) · [Oracle and replay](check.py)

```sh
python3 ports/ffmpeg/recode/av/check.py --stock-build "$STOCK" --work "$SCRATCH/stock"
```

| Stock case | Video pictures | PCM samples | Output packets |
| --- | ---: | ---: | ---: |
| Audio ends first | 29 | 5,489 | 31 |
| Video ends first | 4 | 20,113 | 9 |
| Audio starts 73 ms late | 12 | 12,547 | 16 |
