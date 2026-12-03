# Filter decoded audio and video in FFmpeg

Use `-af` or `-vf` for a single chain and `-filter_complex` for a graph with multiple inputs or outputs. Applications can connect frame sources and sinks through libavfilter. The public names and options come from FFmpeg. A build selects which callbacks run checked Vive procedures. For operations on encoded packets, use a [bitstream filter](../bsf/README.md).

## Try an audio graph

Start with the [focused resampling filter build](aresample/README.md#compare-the-registered-filter). It produces a stock executable and a build with the checked `aresample` callback in `$OUT`. From the same shell, pass a second of mono silence at 48 kHz through a graph that emits 24 kHz audio.

```sh
python3 -c 'import sys; sys.stdout.buffer.write(bytes(48000 * 2))' > "$OUT/in.pcm"
"$OUT/vive/ffmpeg" -v error -f s16le -ar 48000 -ac 1 -i "$OUT/in.pcm" \
  -af aresample=24000 -c:a pcm_s16le -f s16le pipe:1 > "$OUT/out.pcm"
wc -c < "$OUT/out.pcm"
```

Expect 48,000 output bytes. There are 24,000 mono samples, each a signed 16-bit integer. The graph passes decoded frames to the filter, which calls `swr_convert` and drains buffered samples at EOF. The focused build tests the filter's frame handling. Enable the [libswresample provider](../swresample/README.md) to test the checked sample conversion inside that call. The filter guide compares non-silent PCM, timestamps and allocation failures against stock.

## Check which filters your build uses

For several providers in one graph, use the [paired build](../upstream/media.md#build-and-compare). Run `"$OUT/vive/ffmpeg" -filters` to see available registrations and `"$OUT/vive/ffmpeg" -h filter=aresample` for one filter's options. The [provider report](../upstream/media.md#provider-delivery) identifies the checked callers. An optional plug-in can supply the signal processing while Vive handles frames and options. The leaf guides identify these dependencies and the fixtures that exercise each callback.

For a focused build, [prepare the pinned source](../upstream/README.md#prepare-the-source-and-compiler) once. In a component example that uses `ffmpeg.tar.gz` or `/path/to/ffmpeg.tar.gz`, pass `--archive "$ARCHIVE"`. Commands using `python3 -m avfilter.…` run from the Vive root with `PYTHONPATH=ports/ffmpeg`. Use a separate output directory for each pair.

## Build or inspect a filter graph

- **Connect media to an application** — [Public frame sources and sinks](buffers/README.md) · [Media from a file](movie_source/README.md) · [Graph configuration](graph_driver/README.md) · [Worker dispatch](threads/README.md)
- **Diagnose a rejected connection** — [Format list ownership](format_lists/README.md) · [Default queries](graph_formats/README.md) · [Merging lists](negotiation/README.md) · [Audio converter insertion](aresample/README.md)
- **Track a frame** — [Metadata](frame_metadata/README.md) · [Write access](frame_permissions/README.md) · [Time base](settb/README.md) · [Reverse playback](reverse/README.md) · [Rechunk or pad audio](audio_frames/README.md)

## Choose an audio filter

- **Generate samples or apply an expression** — [Silence, tones and noise](signal_sources/README.md) · [Sample expressions](expression_audio/README.md) · [Frequency expressions](fft_expression/README.md) · [Denormal noise](denorm/README.md) · [Speech synthesis](flite_source/README.md)
- **Adjust levels or mix channels** — [Volume](volume/README.md) · [Fades and crossfades](fade/README.md) · [Multiply and mix](audio_mix/README.md) · [Panning](pan/README.md) · [Channel mapping](channel_routing/README.md) · [Amplitude effects](amplitude/README.md) · [Soft clipping](softclip/README.md)
- **Control dynamics and loudness** — [Compressor and gate](audio_dynamics/README.md) · [Companding](compand/README.md) · [Limiter](limiter/README.md) · [Smoothing](dynamic_smooth/README.md) · [Spectral dynamics](spectral_dynamics/README.md) · [Dynamic normalization](dynaudnorm/README.md) · [Loudness normalization](loudnorm/README.md) · [ReplayGain](replaygain/README.md)
- **Adjust tone** — [Biquads](biquads/README.md) · [Cascaded EQ](cascade_eq/README.md) · [Dynamic EQ](dynamic_equalizer/README.md) · [Parametric EQ](parametric_eq/README.md) · [18-band EQ](super_equalizer/README.md) · [FIR EQ](firequalizer/README.md) · [Crossover](crossover/README.md) · [Emphasis](emphasis/README.md) · [Subwoofer boost](subboost/README.md) · [Virtual bass](virtualbass/README.md) · [Exciter](exciter/README.md) · [Crystalizer](crystalizer/README.md)
- **Design a filter or apply an impulse response** — [Frequency response](fir_design_source/README.md) · [EQ coefficients](fir_eq_source/README.md) · [FIR coefficients](fir_sources/README.md) · [Hilbert impulse](hilbert_source/README.md) · [Windowed sinc](sinc_source/README.md) · [FIR convolution](fir_convolution/README.md) · [IIR](iir/README.md) · [Normalized adaptive filters](adaptive/README.md) · [Affine projection](affine_projection/README.md) · [Recursive least squares](recursive_ls/README.md) · [Differentiation and integration](derivative/README.md)
- **Change timing, phase or pitch** — [Tempo](tempo/README.md) · [Channel delay](delay/README.md) · [Distance compensation](compensationdelay/README.md) · [Echo](echo/README.md) · [Phaser, flanger and chorus](delay_modulation/README.md) · [Tremolo and vibrato](modulation/README.md) · [Frequency and phase](frequency_shift/README.md) · [Stereo pulsator](pulsator/README.md) · [Rubber Band](audio_plugins/rubberband/README.md)
- **Render stereo or surround** — [Stereo width](stereo_effects/README.md) · [StereoTools](stereotools/README.md) · [Decorrelation](decorrelate/README.md) · [Surround upmix](surround/README.md) · [Binaural rendering](headphone/README.md) · [Bauer binaural](bs2b/README.md) · [Crossfeed](crossfeed/README.md) · [Earwax](earwax/README.md) · [SOFA rendering](sofalizer/README.md)
- **Clean up a recording** — [Silence removal](silence_remove/README.md) · [Clicks and clipping](declick/README.md) · [FFT denoising](afftdn/README.md) · [Wavelet denoising](wavelet_denoise/README.md) · [HDCD decoding](hdcd/README.md)
- **Process speech** — [De-essing](deesser/README.md) · [Dialogue enhancement](dialoguenhance/README.md) · [Speech normalization](speechnorm/README.md) · [Speech denoising](rnn_denoise/README.md) · [PocketSphinx recognition](pocketsphinx/README.md) · [Whisper transcription](whisper/README.md)
- **Inspect samples, channels or timing** — [Frame information](ashowinfo/README.md) · [Volume and silence](audio_measurements/README.md) · [Time-domain statistics](astats/README.md) · [Spectral statistics](spectral_stats/README.md) · [Dynamic range](drmeter/README.md) · [EBU R128 loudness](ebur128/README.md) · [Signal quality](audio_quality/README.md) · [Cross-correlation](correlation/README.md)
- **Visualize audio** — [Phase](aphasemeter/README.md) · [Stereo vectorscope](avectorscope/README.md) · [Bit scope](abitscope/README.md) · [Volume display](showvolume/README.md) · [Waveform display](showwaves/README.md)
- **Host a plug-in** — [LADSPA](audio_plugins/ladspa/README.md) · [LV2](audio_plugins/lv2/README.md)

## Choose a video filter

- **Generate or transform pictures** — [Test patterns](testsrc/README.md) · [Plane, geometry and field filters](VIDEO.md) · [Synchronized masks](masks/README.md) · [360° projections](v360/README.md) · [LCEVC enhancement](lcevc/README.md)
- **Inspect pixels and compare images** — [Pixels and data](video_datascope/README.md) · [Vectorscope](video_vectorscope/README.md) · [Waveform](video_waveform/README.md) · [Peak signal-to-noise ratio](video_quality/psnr/README.md)
