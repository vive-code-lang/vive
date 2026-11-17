/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The fixed and floating decoders instantiate different native context types. */
#include "host.h"

static ViveMpaPacketHost *host(uint64_t raw)
{
    return (ViveMpaPacketHost *)(uintptr_t)raw;
}

static const ViveAduOps *adu(uint64_t raw)
{
    return (const ViveAduOps *)host(raw)->ops;
}

bool ff_vive_mpa_packet_report(uint64_t raw, uint64_t reason, uint64_t detail)
{
    host(raw)->ops->report(host(raw), reason, detail);
    return true;
}

bool ff_vive_mpa_packet_bind(uint64_t raw, uint64_t member, uint64_t cap, uint64_t nominal,
                             const uint8_t *fields, size_t size, uint64_t *bitrate)
{
    (void)size;
    *bitrate = host(raw)->ops->bind(host(raw), member, cap, nominal, fields);
    return true;
}

bool ff_vive_mpa_packet_decode(uint64_t raw, uint64_t member, uint64_t plane, uint64_t channels,
                               const uint8_t *data, size_t size, uint64_t *status)
{
    *status = host(raw)->ops->decode(host(raw), member, plane, channels, data, size);
    return true;
}

bool ff_vive_adu_start(uint64_t raw, uint64_t frames, uint64_t layout, uint64_t routes,
                       uint64_t sync, uint64_t *status)
{
    *status = adu(raw)->start(host(raw), frames, layout, routes, sync);
    return true;
}

bool ff_vive_adu_clone(uint64_t raw, uint64_t member)
{
    adu(raw)->clone_member(host(raw), member);
    return true;
}

bool ff_vive_adu_flush(uint64_t raw, uint64_t member)
{
    adu(raw)->flush_member(host(raw), member);
    return true;
}

bool ff_vive_adu_output(uint64_t raw, uint64_t samples, uint64_t *status)
{
    *status = adu(raw)->output(host(raw), samples);
    return true;
}

bool ff_vive_adu_silence(uint64_t raw, uint64_t plane, uint64_t channels, uint64_t samples)
{
    adu(raw)->silence(host(raw), plane, channels, samples);
    return true;
}

bool ff_vive_adu_bitrate(uint64_t raw, uint64_t bitrate)
{
    adu(raw)->bitrate(host(raw), bitrate);
    return true;
}
