#ifndef VIVE_PLAY_SOURCE_H
#define VIVE_PLAY_SOURCE_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "../flac_stream.h"

enum PlayFormat { PLAY_FORMAT_AUTO, PLAY_FORMAT_WAVE, PLAY_FORMAT_FLAC, PLAY_FORMAT_Y4M };

/* A pull returns one demux packet converted to native interleaved S16. The
 * source owns that view until the next pull. NULL/zero means clean EOF. */
struct PlaySource {
    FILE *file, *saved;
    struct FlacReader flac;
    bool compressed, seekable;
    uint64_t channels, rate, frame;
    uint8_t state[152], header[42];
    const uint8_t *decoded;
    uint8_t *wire, *pcm;
    size_t wire_cap, pcm_cap;
};

bool play_select(FILE *input, uint64_t forced, uint64_t last, uint64_t flags, uint64_t *format);
bool play_source_open(struct PlaySource *s, FILE *input, uint64_t format);
bool play_source_packet(struct PlaySource *s, uint64_t packet_frames, const uint8_t **pcm,
                        size_t *bytes, uint64_t *first);
bool play_source_seek(struct PlaySource *s, uint64_t target, uint64_t packet_frames);
void play_source_close(struct PlaySource *s);

bool vive_play_audio_layout(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_play_duration(const uint8_t*,size_t,uint64_t*);
bool vive_play_wave_seek_bound(uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_play_seek_frame(uint64_t, uint64_t, uint64_t *);
bool vive_play_audio_drain(uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vive_play_audio_tick(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
#endif
