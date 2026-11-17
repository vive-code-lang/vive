/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_HISTORY_H
#define VIVE_MPA_HISTORY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct ViveMpaHistoryHost ViveMpaHistoryHost;
typedef struct ViveMpaHistoryOps {
    void (*remember)(ViveMpaHistoryHost *, unsigned saved, unsigned extra);
    void (*adu)(ViveMpaHistoryHost *);
    unsigned (*part)(ViveMpaHistoryHost *, unsigned ch, unsigned gr);
    int (*conceal)(ViveMpaHistoryHost *, unsigned ch, unsigned gr, unsigned consumed);
    void (*promote)(ViveMpaHistoryHost *);
    int (*seek)(ViveMpaHistoryHost *, int delta);
    void (*align)(ViveMpaHistoryHost *, int *byte_pos, int *bits_left);
    void (*keep)(ViveMpaHistoryHost *, unsigned count);
    void (*report)(ViveMpaHistoryHost *, bool old, int count);
} ViveMpaHistoryOps;

struct ViveMpaHistoryHost {
    const ViveMpaHistoryOps *ops;
};

bool vive_mpa_history_begin(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *);
bool vive_mpa_history_switch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_mpa_history_finish(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t);
#endif
