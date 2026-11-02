/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_FITS_MUX
#include VIVE_FITS_MUX_BODY
#include "fits_registry.h"

typedef struct {
    AVFormatContext *format;
    const AVPacket *packet;
    uint8_t header[VIVE_FITS_RECORD_BYTES];
} FITSMux;

static inline bool ff_fits_mux_primary(uint64_t job, uint64_t first)
{
    FITSMux *s = (FITSMux *)(uintptr_t)job;
    ((FITSContext *)s->format->priv_data)->first_image = first;
    return true;
}

static inline bool ff_fits_mux_render(uint64_t job, uint64_t w, uint64_t h, uint64_t planes, uint64_t depth, uint64_t first)
{
    FITSMux *s = (FITSMux *)(uintptr_t)job;
    return vive_fits_write_header(s->header, sizeof(s->header), w, h, planes, depth, first);
}

static inline bool ff_fits_mux_header(uint64_t job, uint64_t size)
{
    FITSMux *s = (FITSMux *)(uintptr_t)job;
    avio_write(s->format->pb, s->header, size);
    return true;
}

static inline bool ff_fits_mux_payload(uint64_t job)
{
    FITSMux *s = (FITSMux *)(uintptr_t)job;
    avio_write(s->format->pb, s->packet->data, s->packet->size);
    return true;
}

static int fits_write_header(AVFormatContext *format)
{
    FITSMux s = { .format = format };
    return vive_fits_mux_open((uintptr_t)&s) ? 0 : AVERROR_BUG;
}

static int fits_write_packet(AVFormatContext *format, AVPacket *packet)
{
    FITSMux s = { .format = format, .packet = packet };
    const FITSContext *state = format->priv_data;
    const AVCodecParameters *p = format->streams[0]->codecpar;
    return vive_fits_mux_packet((uintptr_t)&s,
                                p->format,
                                p->width, p->height, state->first_image) ? 0 : AVERROR(EINVAL);
}
