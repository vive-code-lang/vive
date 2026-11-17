#ifndef VIVE_FFMPEG_STANDALONE_COMMAND_H
#define VIVE_FFMPEG_STANDALONE_COMMAND_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ff_cli_video(const uint8_t *, size_t, uint64_t *route);
bool vive_ff_audio_options(const uint8_t *, size_t, uint64_t *input, uint64_t *output,
                           uint64_t *source, uint64_t *rate, uint64_t *channels,
                           uint64_t *mux, uint64_t *codec, uint64_t *rf64,
                           uint64_t *gain, uint64_t *flags);
bool vive_ff_audio_write(uint64_t sink, const uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint64_t from,
                         uint64_t to, uint64_t gain, uint64_t align, uint64_t channels);
bool vive_ff_audio_frame(uint64_t format, uint64_t channels, uint64_t *stride);
enum FFAudioRoute {
    FF_READ_WAVE, FF_FILTER_WAVE, FF_SPOOL_WAVE, FF_WRITE_FLAC, FF_READ_FLAC,
    FF_RAW_TO_STREAM_WAVE, FF_MAP_AUDIO, FF_RAW_AUDIO
};
bool vive_ff_audio_route(uint64_t source, uint64_t mux, uint64_t codec, uint64_t channels,
                         uint64_t mode, uint64_t filtered, uint64_t input_stream,
                         uint64_t output_stream, uint64_t *route);
bool vive_ff_wave_source(uint64_t tag, uint64_t channels, uint64_t align, uint64_t *format);
bool vive_ff_wave_open(uint64_t source, uint64_t channels, uint64_t codec, uint64_t mode,
                       uint64_t unseekable, uint64_t *open);
bool vive_ff_wave_header(uint8_t *, size_t, uint64_t mode, uint64_t codec, uint64_t channels,
                         uint64_t rate, uint64_t mask, uint64_t size, uint64_t *written);
bool vive_ff_wave_payload(uint64_t from, uint64_t to, uint64_t channels, uint64_t align,
                          uint64_t size, uint64_t gain, uint64_t *bytes);

#endif
