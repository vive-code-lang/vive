// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "snapshot.h"
#include "../natural_blockstore/store.h"

bool vive_snapshot_begin(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_snapshot_step(const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t *);
bool vive_snapshot_result(const uint8_t *, size_t, uint64_t, uint8_t *, size_t, uint64_t *);

enum snapshot_status natural_snapshot(const uint8_t doc[40], const uint8_t cid[36],
                                      bool show_deleted, uint8_t output[NATURAL_SNAPSHOT_BYTES],
                                      size_t *size) {
    size_t block_size;
    *size = 0;
    if (!natural_store_body(cid, &block_size)) return SNAPSHOT_MISSING;
    uint8_t state[192];
    if (!vive_snapshot_begin(cid, 36, state, sizeof state)) return SNAPSHOT_INVALID;
    for (size_t remaining = natural_store_count(); remaining > 0; --remaining) {
        size_t index = remaining - 1;
        if (natural_store_is_counter(index)) continue;
        struct natural_batch record;
        uint64_t finished;
        if (!natural_store_record(index, &record)) return SNAPSHOT_INVALID;
        if (!vive_snapshot_step(doc, 40, record.docid, record.docid ? 40 : 0,
                                record.root.cid, record.root.cid ? 36 : 0,
                                record.previous, record.previous ? 36 : 0,
                                record.command, record.command_size,
                                record.field[0].cid, record.field[0].cid ? 36 : 0,
                                record.field[0].body, record.field[0].size,
                                record.field[1].cid, record.field[1].cid ? 36 : 0,
                                record.field[1].body, record.field[1].size,
                                state, sizeof state, index, &finished)) return SNAPSHOT_INVALID;
        if (finished) break;
    }
    uint64_t width;
    if (!vive_snapshot_result(state, sizeof state, show_deleted, output,
                              NATURAL_SNAPSHOT_BYTES, &width)) return SNAPSHOT_INVALID;
    *size = width;
    return SNAPSHOT_OK;
}
