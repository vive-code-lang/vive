/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "canonical_session.h"
#include "canonical_transport.h"
#include "vive_typed_apply.h"

struct canonical_session {
    vv_slot_state state;
    uint8_t command[UINT8_MAX + 1];
    uint8_t scratch[NATURAL_SCRATCH + CANONICAL_TRANSFER_BYTES + CANONICAL_COMMAND_BYTES];
    bool failed;
};

static bool apply(struct canonical_session *s, bool replay, uint8_t *reply, size_t capacity, size_t *written) {
    uint64_t size, action;
    if (!vive_typed_apply(&s->state, replay ? 3 : 4, s->command + 1, s->command[0],
                          s->scratch, sizeof s->scratch, reply, capacity, &size, &action) ||
        action != (replay ? 0u : 1u)) {
        s->failed = true;
        return false;
    }
    *written = size;
    return true;
}

struct canonical_session *canonical_session_open(const char *path) {
    struct canonical_session *s = calloc(1, sizeof *s);
    if (!s) return NULL;
    if (!canonical_open(path, s->command, s->scratch + NATURAL_SCRATCH)) {
        free(s);
        return NULL;
    }
    bool replay;
    uint8_t reply[UINT8_MAX];
    size_t size;
    while (canonical_next(&replay)) {
        if (!replay) return s;
        if (!apply(s, true, reply, sizeof reply, &size)) break;
    }
    canonical_session_close(&s);
    return NULL;
}

bool canonical_session_apply(struct canonical_session *s, const uint8_t *request, size_t length,
                             uint8_t *reply, size_t capacity, size_t *written) {
    if (s->failed || length > UINT8_MAX) return false;
    s->command[0] = (uint8_t)length;
    memcpy(s->command + 1, request, length);
    return apply(s, false, reply, capacity, written);
}

bool canonical_session_close(struct canonical_session **session) {
    struct canonical_session *s = *session;
    if (!s) return true;
    vv_slot_state_dispose(&s->state);
    bool closed = canonical_close() && !s->failed;
    free(s);
    *session = NULL;
    return closed;
}
