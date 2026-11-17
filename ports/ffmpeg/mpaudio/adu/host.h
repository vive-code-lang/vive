/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_PACKET_HOST_H
#define VIVE_MPA_PACKET_HOST_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct ViveMpaPacketHost ViveMpaPacketHost;
typedef struct ViveMpaPacketOps {
    void (*report)(ViveMpaPacketHost *, unsigned reason, int detail);
    int (*bind)(ViveMpaPacketHost *, unsigned member, unsigned cap, unsigned nominal,
                const uint8_t *fields);
    int (*decode)(ViveMpaPacketHost *, unsigned member, unsigned plane, unsigned channels,
                  const uint8_t *data, size_t size);
} ViveMpaPacketOps;

struct ViveMpaPacketHost {
    const ViveMpaPacketOps *ops;
};

typedef struct ViveAduOps {
    ViveMpaPacketOps packet;
    int (*start)(ViveMpaPacketHost *, unsigned frames, unsigned layout, unsigned routes, unsigned sync);
    void (*clone_member)(ViveMpaPacketHost *, unsigned member);
    void (*flush_member)(ViveMpaPacketHost *, unsigned member);
    int (*output)(ViveMpaPacketHost *, unsigned samples);
    void (*silence)(ViveMpaPacketHost *, unsigned plane, unsigned channels, unsigned samples);
    void (*bitrate)(ViveMpaPacketHost *, uint64_t bitrate);
} ViveAduOps;

bool vive_mpa_adu_open(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_mpa_adu_flush(uint64_t, uint64_t);
bool vive_mpa_adu_single(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_mpa_adu_group(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

bool ff_vive_mpa_packet_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_mpa_packet_bind(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_mpa_packet_decode(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_adu_start(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_adu_clone(uint64_t, uint64_t);
bool ff_vive_adu_flush(uint64_t, uint64_t);
bool ff_vive_adu_output(uint64_t, uint64_t, uint64_t *);
bool ff_vive_adu_silence(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_adu_bitrate(uint64_t, uint64_t);
#endif
