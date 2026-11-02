# Registered Smacker audio decoding

FFmpeg decodes the original mono `wetlogo.smk` and stereo `20130402_vc-error_sound-clicks.smk` to signed 16-bit PCM. The counter covers `smka_decode_frame`. The default reads one output frame from the upstream FATE wetlogo movie. Full-film selectors retain the packet flow, predictor and codebook state across calls.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build smacker-audio --archive /path/to/n8.1.1.tar.gz
./benchmarks/bench study ffmpeg-port-smacker-audio
./benchmarks/bench study ffmpeg-port-smacker-audio -- --all --input smacker=/path/to/the/original/films --artifacts /tmp/smacker-audio-counters
```

Select `wetlogo-first`, `wetlogo-full`, `stereo-first` or `stereo-full` with `--case`. The source for the three original numeric codebook roots is `cc96ca63a`. The archived previous registration is `5544f2cb`, and `af7e7003` adds the complete codebook operation. Both checked builds retain the common registered audio and video providers. The native-predictors intervention replaces only the checked 8-bit and 16-bit predictors with their C implementations. Each run checks every PCM byte before accepting its counts.

The complete films produced 313,104 and 4,627,060 identical bytes. In the original-stage replay the complete checked codebook added 15,590 and 283,324 instructions over its checked numeric predecessor. The complete checked decoder was 51.3% and 32.5% above stock.

In the separate four-arm intervention, the mono decoder executed 5,673,558 instructions in stock, 8,547,264 with the full checked registration, and 6,098,165 with native predictors. The stereo counts were 183,255,514, 242,845,279 and 192,589,215. Replacing only the predictors removed 85.2% and 84.3% of the respective gaps. The checked codebook’s inclusive call cost includes FFmpeg services invoked inside it, so its own overhead is best measured against its actual predecessor. Full-film counts show small variation across separate processes.

The default build compiles the pinned Core issuer, then emits the checked providers from their original sources and compiles them against the stage’s runtime headers. Use `--native-c /path/to/nativeC` to supply a prebuilt matching issuer. Supply the stereo film with `--input stereo=/path/to/20130402_vc-error_sound-clicks.smk` or a film directory as above. [Original two-origin profiles](historical-linux.json.gz) · [Fresh original-stage counters](qualified-linux.json.gz) · [Predictor intervention](predictor-intervention.json.gz)
