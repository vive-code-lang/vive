#include "canonical_transport.h"
#include "../natural_snapshot/snapshot.h"
#include "../natural_blockstore/store.h"
#include "../bootstrap_journal/records.h"
#include <string.h>

// The checked application writes only changed blocks into this transfer area.
// It is temporary and is never a second persistent record format.
struct transfer {
    uint8_t docid[40], previous[36], cid[3][36];
    uint8_t field[2][320], root[384];
};
_Static_assert(sizeof(struct transfer) == CANONICAL_TRANSFER_BYTES, "canonical transfer width");

static struct transfer *io;
static uint8_t *command;
static size_t binding, current, scan;
static bool need_binding, replaying, projecting, selected;
static uint8_t docid[40], *projected_command;
static struct natural_batch recorded;

bool canonical_open(const char *path, uint8_t *request, uint8_t *transfer) {
    if (!natural_store_open(path)) return false;
    io = (struct transfer *)transfer;
    command = request;
    projected_command = transfer + CANONICAL_TRANSFER_BYTES;
    // The store validated every batch at open. Replay the binding here and
    // let the checked client request individual document histories on demand.
    binding = 0;
    while (binding < natural_store_count() && natural_store_is_counter(binding)) ++binding;
    need_binding = binding < natural_store_count();
    selected = projecting = false;
    return true;
}

bool canonical_next(bool *replay) {
    replaying = need_binding;
    if (replaying) {
        need_binding = false;
        current = binding;
        if (!natural_store_record(current, &recorded)) return false;
        command[0] = (uint8_t)recorded.command_size;
        memcpy(command + 1, recorded.command, recorded.command_size);
    }
    *replay = replaying;
    return true;
}

static bool select_document(void) {
    bool changed = !selected || memcmp(docid, io->docid, sizeof docid) != 0;
    if (changed) {
        memcpy(docid, io->docid, sizeof docid);
        selected = true;
        scan = binding + 1;
    }
    return changed;
}

static bool next_document(uint64_t *length) {
    while (scan < natural_store_count()) {
        current = scan++;
        if (natural_store_is_counter(current)) continue;
        if (!natural_store_record(current, &recorded)) return false;
        if (memcmp(recorded.docid, docid, sizeof docid) != 0) continue;
        projecting = true;
        memcpy(projected_command, recorded.command, recorded.command_size);
        *length = recorded.command_size;
        return true;
    }
    projecting = false;
    *length = 0;
    return true;
}

bool canonical_close(void) {
    return natural_store_close();
}

static struct natural_block block(const uint8_t *cid, const uint8_t *body, size_t size) {
    return size ? (struct natural_block){cid, body, size} : (struct natural_block){0};
}

static bool same_optional(const uint8_t *a, const uint8_t *b, size_t n) {
    return a && b ? memcmp(a, b, n) == 0 : a == b;
}

static bool same_block(struct natural_block a, struct natural_block b) {
    return a.size == b.size && (!a.size || (memcmp(a.cid, b.cid, 36) == 0 &&
                                             memcmp(a.body, b.body, a.size) == 0));
}

bool typed_commit_blocks(uint64_t op, uint64_t a, uint64_t b, uint64_t root,
                         uint64_t *decision, uint64_t *ordinal) {
    struct natural_batch batch = {.command = command + 1, .command_size = command[0]};
    if (op != 17) {
        batch.docid = io->docid;
        if (op != 18 && op != 32) batch.previous = io->previous;
        batch.field[0] = block(io->cid[0], io->field[0], a);
        batch.field[1] = block(io->cid[1], io->field[1], b);
        batch.root = block(io->cid[2], io->root, root);
    }
    if (op == 32) {
        batch.command += 2; // unwrap the original 01 12 command
        batch.command_size -= 2;
        enum natural_decision d = natural_store_group_stage(&batch);
        *decision = d;
        *ordinal = 0;
        return d != NATURAL_IO;
    }
    if (replaying || projecting) {
        // A replay is read-only. Compare the regenerated projection against
        // exactly this authoritative record before publishing its staged row.
        if (!same_optional(batch.docid, recorded.docid, 40) ||
            !same_optional(batch.previous, recorded.previous, 36) ||
            !same_block(batch.field[0], recorded.field[0]) ||
            !same_block(batch.field[1], recorded.field[1]) || !same_block(batch.root, recorded.root))
            return records_invalid("canonical replay disagrees with committed blocks");
        *decision = NATURAL_APPEND;
        *ordinal = current;
        return true;
    }
    size_t ticket = 0;
    enum natural_decision d = natural_store_commit(&batch, &ticket);
    if (d == NATURAL_IO) return false;
    *decision = d;
    *ordinal = ticket;
    return true;
}

bool typed_fetch_blocks(uint64_t op, uint64_t offset, uint64_t *reason, uint64_t *total,
                        uint64_t *width, uint64_t *ordinal) {
    uint8_t *buffer = (uint8_t *)io;
    *reason = *total = *width = *ordinal = 0;
    // Private fetches select and replay a document, or describe one committed
    // record to the checked DocID scan. Public lookups start at 27.
    if (op == 0) { *width = select_document(); return true; }
    if (op == 1) return next_document(width);
    if (op == 2) {
        *total = natural_store_count();
        if (offset >= *total || natural_store_is_counter(offset)) return true;
        struct natural_batch row;
        if (!natural_store_record(offset, &row)) return false;
        *ordinal = row.command[1];
        if (row.docid) {
            memcpy(buffer, row.docid, sizeof io->docid);
            *width = sizeof io->docid;
        }
        return true;
    }
    if (op == 30) {
        if (binding == natural_store_count()) { *reason = 7; return true; }
        struct natural_batch bound;
        if (!natural_store_record(binding, &bound)) return false;
        memcpy(buffer, bound.command, bound.command_size);
        *width = bound.command_size;
        return true;
    }
    if (op == 29) {
        size_t size;
        *reason = natural_snapshot(buffer, buffer + 40, offset != 0, buffer, &size);
        *width = size;
        return true;
    }
    if (op == 27) {
        size_t size = 0;
        const uint8_t *body = natural_store_body(buffer, &size);
        if (!body) { *reason = 9; return true; }
        if (offset > size) { *reason = 1; return true; }
        *total = size;
        *width = size - offset < 128 ? size - offset : 128;
        memcpy(buffer, body + offset, *width);
        return true;
    }
    size_t ticket;
    const uint8_t *head = natural_store_head(buffer, &ticket);
    if (!head) { *reason = 7; return true; }
    memcpy(buffer, head, 36);
    *ordinal = ticket;
    return true;
}

bool typed_group_control(uint64_t op, uint64_t count, uint64_t *reason) {
    enum natural_decision d = NATURAL_APPEND;
    switch (op) {
    case 31: d = natural_store_group_begin(count); break;
    case 33:
        d = natural_store_group_commit();
        if (d == NATURAL_APPEND) selected = false;
        break;
    case 34: natural_store_group_abort(); break;
    case 35: natural_store_group_reject(); break;
    }
    *reason = d == NATURAL_APPEND ? 0 : d == NATURAL_FULL ? 19 : 21;
    return d != NATURAL_IO;
}

bool typed_reject_record(void) {
    return records_invalid("checked collection refused a recorded mutation");
}
