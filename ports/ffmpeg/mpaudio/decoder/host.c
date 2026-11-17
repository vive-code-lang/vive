/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Lower the checked word ABI to the decoder's selected sample type. */
#include "host.h"
static ViveMpaDecoderHost *host(uint64_t raw) { return (ViveMpaDecoderHost *)(uintptr_t)raw; }

#define QUERY(name) \
    bool ff_vive_mpd_##name(uint64_t raw, uint64_t *result) \
    { *result = host(raw)->ops->name(host(raw)); return true; }
QUERY(float_dsp)
QUERY(position)
QUERY(subbands)
QUERY(output)
QUERY(layout)
#undef QUERY

#define CHANNEL(name) \
    bool ff_vive_mpd_##name(uint64_t raw, uint64_t ch, uint64_t gr, uint64_t *result) \
    { *result = host(raw)->ops->name(host(raw), ch, gr); return true; }
CHANNEL(exponents)
CHANNEL(reorder)
CHANNEL(antialias)
CHANNEL(hybrid)
#undef CHANNEL

bool ff_vive_mpd_configure(uint64_t raw, uint64_t packed, uint64_t adu)
{
    host(raw)->ops->configure(host(raw), packed, adu);
    return true;
}

bool ff_vive_mpd_input(uint64_t raw, uint64_t offset, uint64_t bytes, uint64_t samples, uint64_t crc)
{
    host(raw)->ops->input(host(raw), offset, bytes, samples, crc);
    return true;
}

bool ff_vive_mpd_side(uint64_t raw, uint64_t *rc, uint64_t *granules, uint64_t *back)
{
    int n = 0, bytes = 0;
    *rc = host(raw)->ops->side(host(raw), &n, &bytes);
    *granules = n;
    *back = bytes;
    return true;
}

bool ff_vive_mpd_history_begin(uint64_t raw, uint64_t back, uint64_t granules, uint64_t *rc,
                               uint64_t *first)
{
    int start = 0;
    *rc = host(raw)->ops->history_begin(host(raw), back, granules, &start);
    *first = start;
    return true;
}

bool ff_vive_mpd_scales(uint64_t raw, uint64_t ch, uint64_t gr, uint64_t *rc,
                        uint64_t *start, uint64_t *length)
{
    int at, bits;
    *rc = host(raw)->ops->scales(host(raw), ch, gr, &at, &bits);
    *start = at;
    *length = bits;
    return true;
}

bool ff_vive_mpd_entropy(uint64_t raw, uint64_t ch, uint64_t gr, uint64_t end, uint64_t *rc)
{
    *rc = host(raw)->ops->entropy(host(raw), ch, gr, (int)end);
    return true;
}

bool ff_vive_mpd_stereo(uint64_t raw, uint64_t gr, uint64_t *rc)
{
    *rc = host(raw)->ops->stereo(host(raw), gr);
    return true;
}

bool ff_vive_mpd_skip(uint64_t raw, uint64_t bits)
{
    host(raw)->ops->skip(host(raw), (int)bits);
    return true;
}

bool ff_vive_mpd_history_finish(uint64_t raw, uint64_t slots, uint64_t *rc)
{
    *rc = host(raw)->ops->history_finish(host(raw), (int)slots);
    return true;
}

bool ff_vive_mpd_synthesize(uint64_t raw, uint64_t ch, uint64_t slot, uint64_t plane,
                            uint64_t offset, uint64_t stride, uint64_t *rc)
{
    *rc = host(raw)->ops->synthesize(host(raw), ch, slot, plane, offset, stride);
    return true;
}
