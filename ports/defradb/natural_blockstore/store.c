// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "store.h"
#include "store_frame.inc"
#include "../bootstrap_journal/records.h"
#include <stdlib.h>
#include <string.h>

enum { ROW = 1476, LIMIT = 4096 };
static uint8_t (*rows)[ROW];
static size_t used;
static bool unusable;
static char *store_path;
static struct { bool active, failed; size_t count, staged; } group;

bool vive_store_admit(const uint8_t *, size_t, uint64_t, uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_store_body(const uint8_t *, size_t, uint64_t, const uint8_t *, size_t,
                     uint64_t *, uint64_t *);
bool vive_store_latest(const uint8_t *, size_t, uint64_t, const uint8_t *, size_t,
                       uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

bool vive_store_pn_admit(const uint8_t *, size_t, uint64_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                         uint64_t *, uint64_t *);
bool vive_store_pn_state(const uint8_t *, size_t, uint64_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint64_t *);

static enum natural_counter_decision admit_counter(uint8_t row[ROW], bool replay,
                                                   struct natural_counter_receipt *receipt) {
    uint8_t scratch[1947];
    uint64_t verdict, ordinal;
    if (!vive_store_pn_admit((const uint8_t *)rows, used * ROW, used, row, ROW,
                             scratch, sizeof scratch, receipt->state, sizeof receipt->state,
                             replay, &verdict, &ordinal)) return PN_INVALID;
    receipt->ordinal = ordinal;
    return (enum natural_counter_decision)verdict;
}

static enum natural_decision admit(uint8_t row[ROW], size_t count, bool replay, uint64_t *ordinal) {
    uint8_t scratch[3855];
    uint64_t decision;
    if (!vive_store_admit((const uint8_t *)rows, count * ROW, count, row, ROW,
                          scratch, sizeof scratch, replay, &decision, ordinal))
        return NATURAL_INVALID;
    return (enum natural_decision)decision;
}

bool natural_store_open(const char *path) {
    if (rows) return false;
    rows = malloc(LIMIT * sizeof *rows);
    if (!rows) return false;
    store_path = malloc(strlen(path) + 1);
    if (!store_path) { free(rows); rows = NULL; return false; }
    strcpy(store_path, path);
    if (!records_open(path, "VIVE-NATURAL-BLOCKSTORE 1\n", ROW)) goto failed;
    uint8_t row[ROW];
    enum journal_step step;
    while ((step = records_read(row)) == JOURNAL_REPLAY) {
        uint64_t ordinal;
        struct natural_counter_receipt pn;
        bool accepted = row[3] == 2 ? admit_counter(row, true, &pn) == PN_APPLIED
                                    : admit(row, used, true, &ordinal) == NATURAL_APPEND;
        if (!accepted) {
            records_invalid("invalid complete natural commit");
            goto failed;
        }
        memcpy(rows[used++], row, ROW);
    }
    if (step == JOURNAL_TERMINAL) return true;
failed:
    natural_store_close();
    return false;
}

bool natural_store_close(void) {
    if (!rows) return true;
    free(rows);
    free(store_path);
    store_path = NULL;
    natural_store_group_abort();
    rows = NULL;
    used = 0;
    unusable = false;
    return records_close();
}

size_t natural_store_count(void) { return used; }

static bool encode_blocks(uint8_t row[ROW], struct natural_block first,
                          struct natural_block second, struct natural_block root) {
    const struct natural_block blocks[] = {first, second, root};
    for (size_t i = 0; i < 3; ++i) {
        struct natural_block b = blocks[i];
        if ((b.body != NULL) != (b.size != 0)) return false;
        if (!vive_store_block(row, ROW, i, b.cid, b.cid ? 36 : 0, b.body, b.size)) return false;
    }
    return true;
}

static bool append(const uint8_t row[ROW]) {
    if (!records_append(row)) {
        unusable = true;
        return false;
    }
    memcpy(rows[used++], row, ROW);
    return true;
}

static bool encode_row(const struct natural_batch *batch, uint8_t row[ROW]) {
    memset(row, 0, ROW);
    return batch->command &&
           vive_store_header(row, ROW, batch->command, batch->command_size,
                             batch->docid, batch->docid ? 40 : 0,
                             batch->previous, batch->previous ? 36 : 0) &&
           encode_blocks(row, batch->field[0], batch->field[1], batch->root);
}

enum natural_decision natural_store_commit(const struct natural_batch *batch, size_t *ordinal) {
    if (!rows || unusable) return NATURAL_IO;
    if (group.active) return NATURAL_CONFLICT;
    uint8_t row[ROW];
    if (!encode_row(batch, row)) return NATURAL_INVALID;
    uint64_t ticket;
    enum natural_decision decision = admit(row, used, false, &ticket);
    if (decision == NATURAL_APPEND && !append(row)) return NATURAL_IO;
    if (decision == NATURAL_APPEND || decision == NATURAL_REPEAT) *ordinal = ticket;
    return decision;
}

enum natural_decision natural_store_group_begin(size_t count) {
    if (!rows || unusable) return NATURAL_IO;
    if (group.active) return NATURAL_CONFLICT;
    if (count > LIMIT - used) return NATURAL_FULL;
    group.active = true;
    group.count = count;
    return NATURAL_APPEND;
}

void natural_store_group_reject(void) {
    if (group.active) group.failed = true;
}

void natural_store_group_abort(void) {
    memset(&group, 0, sizeof group);
}

enum natural_decision natural_store_group_stage(const struct natural_batch *batch) {
    if (!rows || unusable) return NATURAL_IO;
    if (!group.active || group.failed) return NATURAL_CONFLICT;
    group.failed = true;
    if (group.staged == group.count || batch->command_size < 3 || !batch->command ||
        batch->command[0] != 1 || batch->command[1] != 18 || !batch->docid || batch->previous)
        return NATURAL_INVALID;
    size_t count = used + group.staged;
    uint64_t base, offset, width, height, ticket;
    if (!vive_store_latest((const uint8_t *)rows, count * ROW, count, batch->docid, 40,
                           2, &base, &offset, &width, &height)) return NATURAL_INVALID;
    if (width) return rows[base / ROW][4] == 25 ? NATURAL_RETIRED : NATURAL_LIVE;
    if (!encode_row(batch, rows[count])) return NATURAL_INVALID;
    enum natural_decision d = admit(rows[count], count, false, &ticket);
    if (d != NATURAL_APPEND) return d == NATURAL_REPEAT ? NATURAL_CONFLICT : d;
    ++group.staged;
    group.failed = false;
    return NATURAL_APPEND;
}

enum natural_decision natural_store_group_commit(void) {
    if (!rows || unusable) return NATURAL_IO;
    bool complete = group.active && !group.failed && group.staged == group.count;
    size_t count = group.staged;
    natural_store_group_abort();
    if (!complete) return NATURAL_CONFLICT;
    if (count && !records_publish(store_path, rows, used + count)) {
        unusable = true;
        return NATURAL_IO;
    }
    used += count;
    return NATURAL_APPEND;
}

static struct natural_block decode_block(const uint8_t row[ROW], size_t slot) {
    uint64_t cid, start, size;
    if (vive_block_slot(row, ROW, slot, &cid, &start, &size) && size)
        return (struct natural_block){row + cid, row + start, size};
    return (struct natural_block){0};
}

bool natural_store_record(size_t ordinal, struct natural_batch *batch) {
    if (unusable || ordinal >= used) return false;
    const uint8_t *p = rows[ordinal];
    uint64_t command, size, doc, previous;
    if (!vive_store_record_header(p, ROW, &command, &size, &doc, &previous)) return false;
    *batch = (struct natural_batch){.command=p+command, .command_size=size};
    if (doc) {
        batch->docid = p + doc;
        if (previous) batch->previous = p + previous;
        batch->field[0] = decode_block(p, 0);
        batch->field[1] = decode_block(p, 1);
        batch->root = decode_block(p, 2);
    }
    return true;
}

const uint8_t *natural_store_body(const uint8_t cid[36], size_t *size) {
    uint64_t offset, n;
    if (!rows || unusable || !vive_store_body((const uint8_t *)rows, used*ROW, used,
                                               cid, 36, &offset, &n) || !n) return NULL;
    *size = n;
    return (const uint8_t *)rows + offset;
}

const uint8_t *natural_store_head(const uint8_t docid[40], size_t *ordinal) {
    uint64_t base, offset, width, height;
    if (!rows || unusable || !vive_store_latest((const uint8_t *)rows, used*ROW, used,
                        docid, 40, 2, &base, &offset, &width, &height) || !width) return NULL;
    *ordinal = base / ROW;
    return (const uint8_t *)rows + base + 1050;
}


bool natural_store_is_counter(size_t ordinal) {
    return !unusable && ordinal < used && rows[ordinal][3] == 2;
}

enum natural_counter_decision natural_store_counter_commit(const struct natural_counter_batch *b,
                                                           struct natural_counter_receipt *out) {
    if (!rows || unusable) return PN_IO;
    if (group.active) return PN_CONFLICT;
    uint8_t row[ROW] = {0};
    bool seed = b->kind == NATURAL_PN_SEED;
    if (seed && (!b->version || !b->name)) return PN_INVALID;
    if (!vive_store_pn_header(row, ROW, b->kind, b->docid, b->docid ? 40 : 0,
                              seed ? b->version : NULL, seed ? 59 : 0,
                              seed ? b->name : NULL, seed ? b->name_size : 0) ||
        !encode_blocks(row, b->field, b->other, b->root)) return PN_INVALID;
    struct natural_counter_receipt next;
    enum natural_counter_decision decision = admit_counter(row, false, &next);
    if (decision == PN_APPLIED && !append(row)) return PN_IO;
    if (decision == PN_APPLIED || decision == PN_REPEAT) *out = next;
    return decision;
}

bool natural_store_counter_state(const uint8_t docid[40], struct natural_counter_receipt *out) {
    if (!rows || unusable) return false;
    uint64_t ordinal;
    if (!vive_store_pn_state((const uint8_t *)rows, used*ROW, used, docid, 40,
                             out->state, sizeof out->state, &ordinal) || ordinal == used)
        return false;
    out->ordinal = ordinal;
    return true;
}

bool natural_store_counter_record(size_t ordinal, struct natural_counter_batch *out) {
    if (unusable || ordinal >= used) return false;
    const uint8_t *p = rows[ordinal];
    uint64_t kind, doc, version, name, width;
    if (!vive_store_counter_fields(p, ROW, &kind, &doc, &version, &name, &width)) return false;
    *out = (struct natural_counter_batch){.kind=kind, .docid=p+doc, .version=p+version,
        .name=p+name, .name_size=width, .field=decode_block(p, 0), .other=decode_block(p, 1),
        .root=decode_block(p, 2)};
    return true;
}
