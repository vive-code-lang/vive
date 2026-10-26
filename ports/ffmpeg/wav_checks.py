"""Compare high-rate and empty WAV files with the bitexact FFmpeg muxer."""

import struct

from fixtures import CODEC, RAW, chunks, command, compare_bytes, execute


def check_wav_edges(ffmpeg, vive, tmp):
    results = []
    tags = {"s16le": 1, "alaw": 6, "mulaw": 7}
    guid_suffix = bytes.fromhex("00 00 10 00 80 00 00 aa 00 38 9b 71")

    # Test the threshold on both sides. Three mono G.711 frames also require a pad.
    cases = [(fmt, channels, rate, 3) for fmt in RAW for channels in (1, 2)
             for rate in (48000, 48001)]
    cases += [(fmt, channels, rate, 0) for fmt in RAW
              for channels, rate in ((1, 8000), (2, 96000))]
    for fmt, channels, rate, frames in cases:
        label = f"WAV {fmt} {channels}ch {rate}Hz {frames} frames"
        pcm = struct.pack(f"<{frames * channels}h", *([1234] * (frames * channels)))
        waves = []
        for binary, name in ((ffmpeg, "ffmpeg"), (vive, "vive")):
            path = tmp / f"{name}-{fmt}-{channels}-{rate}-{frames}.wav"
            args = command(binary, name, "s16le", "-", "wav", path, rate=rate,
                           channels=channels, out_codec=CODEC[fmt])
            if name == "ffmpeg":
                args[-1:-1] = ["-bitexact"]  # omit encoder-identifying metadata
            else:
                args.insert(1, "-y")
            execute(args, pcm)
            waves.append(path.read_bytes())
            if not frames:
                # The upstream fact word is one, but neither decoder emits a sample.
                decoded = execute(command(binary, name, "wav", path, "s16le", "-"))
                compare_bytes(label + " decoded empty stream", decoded, b"")

        compare_bytes(label, waves[1], waves[0])
        parts = dict(chunks(waves[1]))
        bits = 16 if fmt == "s16le" else 8
        if rate > 48000:
            extension = struct.pack("<HHII", 22, bits, 4 if channels == 1 else 3, tags[fmt])
            compare_bytes(label + " extensible fields", parts[b"fmt "][16:], extension + guid_suffix)
        if fmt != "s16le":
            compare_bytes(label + " fact", parts[b"fact"], struct.pack("<I", frames or 1))
        if len(parts[b"data"]) != frames * channels * (bits // 8):
            raise AssertionError(label + ": wrong audio payload size")
        results.append({"case": label, "input_bytes": len(pcm), "output_bytes": len(waves[1])})
    return results
