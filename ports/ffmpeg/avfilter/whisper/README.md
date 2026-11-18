# Whisper speech transcription

The `whisper` audio filter passes through mono 16 kHz floating-point audio and
attaches recognized text and duration to frame metadata. It can also write a
text, SRT or JSON record for each recognition segment. For example, this writes
an English subtitle file while preserving the input samples.

```sh
ffmpeg -f f32le -ar 16000 -ac 1 -i speech.f32 \
  -af "whisper=model=/models/ggml-tiny.en.bin:language=en:use_gpu=0:destination=speech.srt:format=srt" \
  -c:a pcm_f32le -f f32le output.f32
```

[Queue handling](audio.vive) batches samples for inference. With a voice
activity model, it submits speech once the configured silence interval has
elapsed. An input frame larger than the queue is processed in pieces and
forwarded once. [Transcription](transcription.vive) publishes annotations
and compacts unconsumed samples. At EOF a pending transcript is attached to
one final silent sample, matching the FFmpeg filter’s public behavior.

The model engine, optional voice activity model and accelerator are supplied
by whisper.cpp. The port uses the same optional SDK as FFmpeg. Model data
stays outside the source tree. When using a private SDK installation, set
`PKG_CONFIG_PATH` to its `lib/pkgconfig` directory and `LIBRARY_PATH` to its
`lib` directory for both the build and the linked test client.

The frame’s `lavfi.whisper.text` concatenates the retained segments, and
`lavfi.whisper.duration` records the submitted audio duration in seconds.
FFmpeg 8.1.1 writes recognized text literally inside JSON strings, so a
quotation mark or backslash in a transcript can produce invalid JSON.

```sh
export PYTHONPATH=ports/ffmpeg
for mode in stock vive; do
  python3 -m avfilter.whisper.build "$mode" --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
done
python3 -m avfilter.whisper.check "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg" \
  --model "$WHISPER_MODEL" --speech "$SPEECH_WAV" --vad-model "$VAD_MODEL"
```

The qualification uses whisper.cpp’s JFK speech fixture, the English tiny
model, and Silero VAD. It compares output samples, recognized words,
metadata timestamps, subtitle records, and queue boundaries with stock FFmpeg.
