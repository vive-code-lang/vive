// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_NATURAL_BLOCKSTORE_H
#define VIVE_NATURAL_BLOCKSTORE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum natural_decision { NATURAL_APPEND, NATURAL_REPEAT, NATURAL_INVALID,
    NATURAL_BAD_BLOCK, NATURAL_MISSING, NATURAL_CONFLICT, NATURAL_FULL, NATURAL_IO,
    NATURAL_LIVE, NATURAL_RETIRED };

struct natural_block {
    const uint8_t *cid;  // 36-byte CIDv1/DAG-CBOR/SHA2-256 frame
    const uint8_t *body;
    size_t size;
};
struct natural_batch {
    const uint8_t *command;  // Accepted v1 command, without the wire length byte
    size_t command_size;
    const uint8_t *docid;    // 40-byte natural ID; NULL for a bind
    const uint8_t *previous; // 36-byte composite CID; NULL at genesis or bind
    struct natural_block field[2]; // Only changed fields, in schema-slot order
    struct natural_block root;
};

// One exclusively locked canonical store per process. Returned views borrow
// storage until close. On IO after an append attempt, reopen before retrying.
bool natural_store_open(const char *path);
bool natural_store_close(void);
size_t natural_store_count(void);
bool natural_store_record(size_t ordinal, struct natural_batch *batch);
enum natural_decision natural_store_commit(const struct natural_batch *batch,
                                           size_t *ordinal);
// Group stages hold ordinary genesis records outside the committed extent.
// A failed stage poisons the group until commit or abort discards it.
enum natural_decision natural_store_group_begin(size_t count);
enum natural_decision natural_store_group_stage(const struct natural_batch *batch);
enum natural_decision natural_store_group_commit(void);
void natural_store_group_reject(void);
void natural_store_group_abort(void);
const uint8_t *natural_store_body(const uint8_t cid[36], size_t *size);
const uint8_t *natural_store_head(const uint8_t docid[40], size_t *ordinal);
enum natural_counter_kind { NATURAL_PN_SEED = 1, NATURAL_PN_RECEIVE = 2 };
enum natural_counter_decision { PN_APPLIED, PN_REPEAT, PN_INVALID, PN_BAD_FIELD_CID,
    PN_BAD_ROOT_CID, PN_BAD_FIELD, PN_BAD_LINK, PN_TIPS_FULL, PN_JOURNAL_FULL,
    PN_CONFLICT, PN_IO, PN_MISSING };
enum { NATURAL_PN_STATE_BYTES = 357 };
struct natural_counter_batch {
    enum natural_counter_kind kind;
    const uint8_t *docid;   // Derived on seed; mandatory on receive
    const uint8_t *version; // 59-byte schema version on seed
    const uint8_t *name;    // Counter field name on seed
    size_t name_size;
    struct natural_block field, other, root; // Other is a linked, headless genesis LWW
};
struct natural_counter_receipt {
    size_t ordinal;
    uint8_t state[NATURAL_PN_STATE_BYTES];
};

// A retry returns the original ordinal with the CURRENT state. A state query
// returns the last accepted PN ordinal. The single-LWW-head API never chooses
// one of two counter roots.
enum natural_counter_decision natural_store_counter_commit(const struct natural_counter_batch *,
                                                            struct natural_counter_receipt *);
bool natural_store_counter_state(const uint8_t docid[40], struct natural_counter_receipt *);
bool natural_store_is_counter(size_t ordinal);
bool natural_store_counter_record(size_t ordinal, struct natural_counter_batch *);
#endif
