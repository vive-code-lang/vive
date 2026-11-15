# Standalone fixed MP3 command

The standalone command handles an explicitly selected `mp3` fixed decoder with `s16le` output. For example, `vive-ffmpeg -c:a mp3 -f mp3 -i input.mp3 -f s16le output.pcm` uses the checked Layer III reader, gapless presentation and fixed synthesis.

It requires no FFmpeg library. At info level it identifies itself as `standalone-checked` on stderr. [Command source](fixed_command.c)

The fixed and registered commands use one parser. Input decoder options apply before `-i`. The last one wins, and the output PCM encoder, if specified, must agree with `-f`. The command admits its first presented frame before it opens the destination. Invalid input or a retained alias cannot truncate an existing file. PCM already published remains available after a later refusal. [Shared parser](command_args.c)

| Input decoder selection | `-f s16le` | `-f f32le` |
| --- | --- | --- |
| Default | Linked default decoder | Linked default decoder |
| `-c:a mp3float` | Linked float decoder | Linked float decoder |
| `-c:a mp3` | Standalone fixed decoder | Linked fixed decoder |

The fixed-only and combined command test binaries each matched stock’s fixed decoder on 30 inputs over both file and pipe. These include seven original LAME encodes, 11 additional samples covering the remaining mono/stereo rates, eight official FATE inputs, three authored MPEG streams and the mixed-channel `l3-he_mode.bit` stream. That stream produced the same 294,912 presentation bytes as stock. The fixed-only build linked the checked exports, ordinary C host, numeric tables and the application’s output opener. The combined harness added the registered FFmpeg libraries and exercised the decoder precedence shown above. [Qualification receipt](results/fixed-command.json)

In a held-open pipe, the command published the first 188 bytes of PCM after the 834th input byte. A truncated following packet produced an error and preserved those bytes. Both file and pipe inputs refused a 32→48 kHz midstream rate change after the stock-identical 345,600-byte prefix. FFmpeg resampled the complete stream to 576,768 bytes. The standalone writer currently supports channel layout changes within the original sample rate.

```sh
python3 ports/ffmpeg/mpaudio/fixed_command_check.py --sanitize \
  --registered .research-cache/ffmpeg/mpaudio-registered/layer3 \
  --lame /path/to/libmp3lame \
  --report ports/ffmpeg/mpaudio/results/fixed-command.json
```

Pass `--app /path/to/vive-ffmpeg` to additionally check the complete application with fixed and linked MP3 support enabled. The receipt records whether that binary was exercised.
