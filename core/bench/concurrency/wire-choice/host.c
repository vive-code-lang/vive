/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "cursor.h"
#include "vive_core.h"
#include <assert.h>
#include <pthread.h>
#include <semaphore.h>
#include <stdio.h>
#include <string.h>

bool vive_branch_run(uint64_t, uint64_t, uint64_t *);
bool vive_branch_cut(uint64_t, uint64_t *);
bool vive_branch_nested(uint64_t *);

/* Hold the selector until the first empty poll, then hold the receiver until
   the nonblocking payload send has tried the slot occupied by the label. */
static sem_t empty_poll, full_send;
static struct observation {
    unsigned mode, offers, selects, sends, receives, opens, closes;
    bool cut, nested;
    uint64_t handle;
    void *backing;
    pthread_t opener;
} run;

bool __real_vv_owned_channel_select(uint64_t, uint64_t, uint64_t);
bool __wrap_vv_owned_channel_select(uint64_t id, uint64_t right, uint64_t wait) {
    if (run.nested) {
        assert(!wait && right == run.selects++);
        return __real_vv_owned_channel_select(id, right, wait);
    }
    if (!run.cut) assert(!sem_wait(&empty_poll));
    bool ok = __real_vv_owned_channel_select(id, right, wait);
    assert(ok != run.cut && right == (run.mode == 0));
    ++run.selects;
    return ok;
}

bool __real_vv_owned_channel_offer(uint64_t, uint64_t *, uint64_t);
bool __wrap_vv_owned_channel_offer(uint64_t id, uint64_t *right, uint64_t wait) {
    if (run.nested) {
        assert(!wait && __real_vv_owned_channel_offer(id, right, wait));
        assert(*right == run.offers++);
        return true;
    }
    if (wait && run.mode) assert(!sem_wait(&full_send));
    bool ok = __real_vv_owned_channel_offer(id, right, wait);
    if (!wait) {
        assert(!ok);
        assert(!sem_post(&empty_poll));
    } else {
        assert(ok && *right == (run.mode == 0));
        ++run.offers;
    }
    return ok;
}

bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    uint64_t handle;
    memcpy(&handle, data.data, sizeof handle);
    assert(data.len == 1 && handle == run.handle);
    bool ok = __real_vv_owned_channel_send(id, data, wait);
    if (!wait) {
        assert(!ok);
        run.backing = data.data;
        assert(!sem_post(&full_send));
    } else {
        assert(ok && run.mode == 1 && data.data == run.backing);
        ++run.sends;
    }
    return ok;
}

bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *out, uint64_t wait) {
    bool ok = __real_vv_owned_channel_receive(id, out, wait);
    assert(ok == (run.mode == 1));
    if (ok) {
        assert(out->len == 1 && out->data == run.backing);
        ++run.receives;
    }
    return ok;
}

bool __real_rf_cursor_open(uint64_t, uint64_t, uint64_t *);
bool __wrap_rf_cursor_open(uint64_t seed, uint64_t count, uint64_t *handle) {
    assert(count == 1 && __real_rf_cursor_open(seed, count, handle));
    ++run.opens;
    run.handle = *handle;
    run.opener = pthread_self();
    return true;
}

bool __real_rf_cursor_close(uint64_t);
bool __wrap_rf_cursor_close(uint64_t handle) {
    assert(handle == run.handle);
    assert((pthread_equal(pthread_self(), run.opener) != 0) == (run.mode == 2));
    ++run.closes;
    return __real_rf_cursor_close(handle);
}

int main(void) {
    const uint64_t seeds[] = {0, 713, UINT64_MAX};
    const uint64_t sentinel = 0xcafef00d;
    for (unsigned mode = 0; mode < 3; ++mode) {
        for (unsigned i = 0; i < sizeof seeds / sizeof *seeds; ++i) {
            run = (struct observation){.mode = mode};
            assert(!sem_init(&empty_poll, 0, 0) && !sem_init(&full_send, 0, 0));
            uint64_t sample = sentinel;
            assert(vive_branch_run(mode, seeds[i], &sample) == (mode != 2));
            assert(sample == (mode == 0 ? 0 : mode == 1 ? seeds[i] : sentinel));
            assert(run.offers == 1 && run.selects == 1);
            assert(run.sends == (mode == 1) && run.receives == run.sends);
            assert(run.opens == (mode != 0) && run.closes == run.opens);
            assert(!rf_cursor_live_for_test());
            assert(!sem_destroy(&empty_poll) && !sem_destroy(&full_send));
        }
    }
    for (unsigned side = 0; side < 2; ++side) {
        run = (struct observation){.mode = side, .cut = true};
        uint64_t sample = sentinel;
        assert(vive_branch_cut(side, &sample) && sample == 1 && run.selects == 1);
    }
    run = (struct observation){.nested = true};
    uint64_t branch = sentinel;
    assert(vive_branch_nested(&branch) && branch == 12);
    assert(run.selects == 2 && run.offers == 2);
    puts("9 joined decisions, 2 closed selections, 6 full-slot refusals, "
         "3 cross-thread transfers, 3 unsent cursor cleanups, 1 delayed nested match, 0 live");
}
