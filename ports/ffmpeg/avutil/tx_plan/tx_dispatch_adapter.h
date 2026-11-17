/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tx_plan_vive.h"

typedef struct ViveTxMatches {
    TXCodeletMatch *rows;
    unsigned capacity;
} ViveTxMatches;

bool ff_vive_tx_append_match(uint64_t frame, uint64_t index, uint64_t token,
                             uint64_t priority, uint64_t *placed)
{
    ViveTxMatches *table = (ViveTxMatches *)(uintptr_t)frame;
    TXCodeletMatch *rows = av_fast_realloc(table->rows, &table->capacity,
                                          (index + 1) * sizeof(*table->rows));
    *placed = rows != NULL;
    if (rows) {
        table->rows = rows;
        rows[index] = (TXCodeletMatch){ (const FFTXCodelet *)(uintptr_t)token, (int32_t)priority };
    }
    return true;
}

typedef struct ViveTxAttempt {
    AVTXContext *parent;
    TXCodeletMatch *matches;
    int count, length, inverse;
    enum AVTXType type;
    FFTXCodeletOptions *options;
    uint64_t flags;
    const void *scale;
} ViveTxAttempt;

static AVTXContext *tx_pending_child(AVTXContext *s)
{
    return &s->sub[s->nb_sub];
}

bool ff_vive_tx_candidates(uint64_t frame, uint64_t *count)
{
    *count = ((ViveTxAttempt *)(uintptr_t)frame)->count;
    return true;
}

bool ff_vive_tx_reserve_children(uint64_t frame, uint64_t *code)
{
    AVTXContext *s = ((ViveTxAttempt *)(uintptr_t)frame)->parent;
    if (!s->sub) s->sub = av_calloc(TX_MAX_SUB, sizeof(*s->sub));
    *code = s->sub ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_tx_initialize(uint64_t frame, uint64_t i, uint64_t *status, uint64_t *map_dir)
{
    ViveTxAttempt *call = (ViveTxAttempt *)(uintptr_t)frame;
    AVTXContext *s = call->parent, *child = tx_pending_child(s);
    const FFTXCodelet *cd = call->matches[i].cd;
    child->len = call->length;
    child->inv = call->inverse;
    child->type = call->type;
    child->flags = cd->flags | call->flags;
    child->cd_self = cd;
    s->fn[s->nb_sub] = cd->function;
    s->cd[s->nb_sub] = cd;
    *status = cd->init ? (int64_t)cd->init(child, cd, call->flags, call->options,
                                         call->length, call->inverse, call->scale) : 0;
    *map_dir = child->map_dir;
    return true;
}

bool ff_vive_tx_reject(uint64_t frame)
{
    AVTXContext *s = ((ViveTxAttempt *)(uintptr_t)frame)->parent;
    s->fn[s->nb_sub] = NULL;
    s->cd[s->nb_sub] = NULL;
    reset_ctx(tx_pending_child(s), 0);
    return true;
}

bool ff_vive_tx_append(uint64_t frame)
{
    ((ViveTxAttempt *)(uintptr_t)frame)->parent->nb_sub++;
    return true;
}

bool ff_vive_tx_discard_empty(uint64_t frame)
{
    AVTXContext *s = ((ViveTxAttempt *)(uintptr_t)frame)->parent;
    if (!s->nb_sub) av_freep(&s->sub);
    return true;
}

bool ff_vive_tx_new_map(uint64_t frame, uint64_t count, uint64_t *address)
{
    AVTXContext *s = tx_pending_child(((ViveTxAttempt *)(uintptr_t)frame)->parent);
    s->map = av_malloc_array(count, sizeof(*s->map));
    *address = (uintptr_t)s->map;
    return true;
}

bool ff_vive_tx_copy_map(uint64_t frame, uint64_t count, uint64_t *backup, uint64_t *out)
{
    AVTXContext *s = tx_pending_child(((ViveTxAttempt *)(uintptr_t)frame)->parent);
    *backup = (uintptr_t)av_memdup(s->map, count*sizeof(*s->map));
    *out = (uintptr_t)s->map;
    return true;
}

bool ff_vive_tx_free_map(uint64_t address)
{
    av_free((void *)(uintptr_t)address);
    return true;
}

bool ff_vive_tx_fill_indices(uint64_t address, uint64_t count, uint64_t big)
{
    return vive_tx_map_identity_or_reverse((uint8_t *)(uintptr_t)address, count * sizeof(int),
                                          count, 0, big);
}

bool ff_vive_tx_invert_indices(uint64_t source, uint64_t target, uint64_t count, uint64_t big)
{
    return vive_tx_map_invert((const uint8_t *)(uintptr_t)source, count * sizeof(int),
                              (uint8_t *)(uintptr_t)target, count * sizeof(int), count, big);
}
