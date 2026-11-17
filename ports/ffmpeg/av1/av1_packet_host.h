/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_metadata.h"

typedef struct {
    AV1Packet *packet;
    const uint8_t *data;
    void *log;
} ViveAV1Packet;

bool ff_vive_av1_packet_slot(uint64_t job, uint64_t capacity, uint64_t *allocated)
{
    AV1Packet *p = ((ViveAV1Packet *)(uintptr_t)job)->packet;
    AV1OBU *slots = av_fast_realloc(p->obus, &p->obus_allocated_size, capacity * sizeof(*slots));
    *allocated = !!slots;
    if (slots) {
        p->obus = slots;
        memset(&slots[p->obus_allocated], 0, sizeof(*slots));
        p->obus_allocated = capacity;
    }
    return true;
}

bool ff_vive_av1_packet_extract(uint64_t job, uint64_t i, uint64_t offset, uint64_t remaining, uint64_t *consumed)
{
    ViveAV1Packet *j = (ViveAV1Packet *)(uintptr_t)job;
    *consumed = ff_av1_extract_obu(&j->packet->obus[i], j->data + offset, remaining, j->log);
    return true;
}

bool ff_vive_av1_packet_payload(uint64_t job, uint64_t i, uint64_t *bits, uint64_t *kind)
{
    AV1OBU *u = &((ViveAV1Packet *)(uintptr_t)job)->packet->obus[i];
    u->size_bits = get_obu_bit_length(u->data, u->size, u->type);
    *kind = u->type;
    *bits = u->size_bits;
    return true;
}

bool ff_vive_av1_packet_skipped(uint64_t job, uint64_t kind)
{
    av_log(((ViveAV1Packet *)(uintptr_t)job)->log, AV_LOG_ERROR, "Invalid OBU of type %d, skipping.\n", (int)kind);
    return true;
}

bool ff_vive_av1_packet_count(uint64_t job, uint64_t count)
{
    ((ViveAV1Packet *)(uintptr_t)job)->packet->nb_obus = count;
    return true;
}

int ff_av1_packet_split(AV1Packet *p, const uint8_t *data, int length, void *logctx)
{
    ViveAV1Packet j = {p, data, logctx};
    uint64_t status;
    return vive_av1_split_packet((uintptr_t)&j, length, p->obus_allocated, INT_MAX / sizeof(AV1OBU),
                                 AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
}
