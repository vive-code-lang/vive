#ifndef VIVE_PLAY_SOURCE_H
#define VIVE_PLAY_SOURCE_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "../flac_stream.h"

/* A pull returns one demux packet converted to native interleaved S16. The
 * source owns that view until the next pull. NULL/zero means clean EOF. */
struct PlaySource {
    FILE *file, *saved;
    struct FlacReader flac;
    bool compressed, seekable, active, finished, replay;
    uint64_t channels, rate, bits, align, tag, frame;
    uint64_t kind, left, seen, data64, samples64, remaining, pad, saved_wire;
    int64_t first_data;
    uint64_t first_wire, first_left, first_seen, first_pad;
    uint8_t *wire, *pcm;
    size_t wire_cap, pcm_cap;
    const uint8_t *pending;
    size_t pending_bytes;
};

bool play_source_open(struct PlaySource *s, FILE *input, const char *format);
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
