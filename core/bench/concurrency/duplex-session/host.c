/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "cursor.h"
#include "vive_core.h"
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_dialog_roundtrip(uint64_t, uint64_t *);
bool vive_dialog_ordered(uint64_t, uint64_t, uint64_t *);

struct lane {
    uint64_t id;
    unsigned sends, receives, send_refused, receive_refused, sender_closed, receiver_closed, close_full;
    unsigned stopped_at, refused_close_at, received_at, closed_at;
    bool producer_on_caller, consumer_on_caller;
};
static struct {
    struct lane lanes[2];
    unsigned made, opens, deny_open, cursor_opens, close_attempts, cursor_closes, reads, eof, launches;
    bool deny_launch, refuse_close;
    uint64_t handle;
    uintptr_t backing;
    unsigned allocations, frees, event;
} run;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_t caller;

static struct lane *lane_for(uint64_t id) {
    for (unsigned i = 0; i < run.made; ++i) if (run.lanes[i].id == id) return &run.lanes[i];
    abort();
}

void *audit_realloc(void *old, size_t bytes) {
    assert(!old && bytes == sizeof(uint64_t));
    void *p = realloc(NULL, bytes);
    assert(p && !run.allocations);
    run.backing = (uintptr_t)p;
    ++run.allocations;
    return p;
}

void audit_free(void *p) {
    if (p) {
        assert(run.backing == (uintptr_t)p && !run.frees);
        ++run.frees;
    }
    free(p);
}

bool __real_vv_owned_channel_new(uint64_t *);
bool __wrap_vv_owned_channel_new(uint64_t *id) {
    if (++run.opens == run.deny_open) return false;
    bool ok = __real_vv_owned_channel_new(id);
    assert(ok && run.made < 2);
    run.lanes[run.made++].id = *id;
    return true;
}

bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    assert(data.len == 1 && data.cap == 1 && (uintptr_t)data.data == run.backing);
    bool ok = __real_vv_owned_channel_send(id, data, wait);
    pthread_mutex_lock(&lock);
    struct lane *lane = lane_for(id);
    lane->producer_on_caller = pthread_equal(pthread_self(), caller);
    if (ok) ++lane->sends; else ++lane->send_refused;
    pthread_mutex_unlock(&lock);
    return ok;
}

bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *out, uint64_t wait) {
    bool ok = __real_vv_owned_channel_receive(id, out, wait);
    pthread_mutex_lock(&lock);
    struct lane *lane = lane_for(id);
    if (ok) {
        assert(out->len == 1 && out->cap == 1 && (uintptr_t)out->data == run.backing);
        ++lane->receives;
        lane->received_at = ++run.event;
        lane->consumer_on_caller = pthread_equal(pthread_self(), caller);
    } else {
        ++lane->receive_refused;
    }
    pthread_mutex_unlock(&lock);
    return ok;
}

bool __real_vv_owned_channel_end_send(uint64_t);
bool __wrap_vv_owned_channel_end_send(uint64_t id) {
    bool ok = __real_vv_owned_channel_end_send(id);
    pthread_mutex_lock(&lock);
    if (ok) {
        struct lane *lane = lane_for(id);
        ++lane->sender_closed;
        lane->stopped_at = ++run.event;
    }
    pthread_mutex_unlock(&lock);
    return ok;
}

bool __real_vv_owned_channel_end_receive(uint64_t);
bool __wrap_vv_owned_channel_end_receive(uint64_t id) {
    bool ok = __real_vv_owned_channel_end_receive(id);
    pthread_mutex_lock(&lock);
    struct lane *lane = lane_for(id);
    if (ok) {
        ++lane->receiver_closed;
        lane->closed_at = ++run.event;
    } else {
        ++lane->close_full;
        lane->refused_close_at = ++run.event;
    }
    pthread_mutex_unlock(&lock);
    return ok;
}

bool __real_rf_cursor_open(uint64_t, uint64_t, uint64_t *);
bool __wrap_rf_cursor_open(uint64_t start, uint64_t count, uint64_t *out) {
    assert(count == 1 && !run.cursor_opens);
    bool ok = __real_rf_cursor_open(start, count, out);
    assert(ok);
    run.handle = *out;
    ++run.cursor_opens;
    return ok;
}

bool __real_rf_cursor_next(uint64_t, uint64_t *);
bool __wrap_rf_cursor_next(uint64_t handle, uint64_t *out) {
    assert(handle == run.handle);
    *out = 93;
    bool ok = __real_rf_cursor_next(handle, out);
    if (ok) ++run.reads;
    else { assert(*out == 93); ++run.eof; }
    return ok;
}

bool __real_rf_cursor_close(uint64_t);
bool __wrap_rf_cursor_close(uint64_t handle) {
    assert(handle == run.handle && !run.cursor_closes);
    ++run.close_attempts;
    if (run.refuse_close && run.close_attempts == 1) return false;
    bool ok = __real_rf_cursor_close(handle);
    assert(ok);
    ++run.cursor_closes;
    return ok;
}

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*start)(void *), void *arg) {
    ++run.launches;
    return run.deny_launch ? EAGAIN : __real_pthread_create(thread, attr, start, arg);
}

static void settled(void) {
    for (unsigned i = 0; i < run.made; ++i)
        assert(run.lanes[i].sender_closed == 1 && run.lanes[i].receiver_closed == 1);
    assert(run.allocations == run.frees && run.cursor_opens == run.cursor_closes && !rf_cursor_live_for_test());
}

int main(void) {
    caller = pthread_self();
    const uint64_t words[] = {0, 713, UINT64_MAX};
    unsigned roots = 0, cursors = 0, retried = 0, self_polls = 0, close_refusals = 0, reply_refusals = 0;
    for (unsigned i = 0; i < 3; ++i) for (unsigned mode = 0; mode < 4; ++mode) {
        memset(&run, 0, sizeof run);
        run.refuse_close = i != 0;
        uint64_t value = 93;
        bool ok = mode ? vive_dialog_ordered(words[i], mode - 1, &value) : vive_dialog_roundtrip(words[i], &value);
        assert(ok && value == (mode == 2 ? 713 : words[i]));
        struct lane *request = &run.lanes[0], *reply = &run.lanes[1];
        assert(run.made == 2 && request->id != reply->id && request->sends == 1 && request->receives == 1);
        assert(!request->send_refused && !request->receive_refused && !request->close_full);
        assert(reply->sends == (mode != 2) && reply->receives == (mode != 2));
        assert(reply->send_refused == (mode == 2) && reply->close_full == (mode == 3));
        assert(reply->receive_refused == (mode == 1 || mode == 3));
        assert(run.allocations == 1 && run.cursor_opens == 1 && run.reads == 1 && run.eof == 1);
        assert(run.close_attempts == 1 + run.refuse_close && run.launches == (mode == 0));
        if (mode == 0) {
            assert(request->producer_on_caller != request->consumer_on_caller);
            assert(request->producer_on_caller == reply->consumer_on_caller);
            assert(request->consumer_on_caller == reply->producer_on_caller);
        }
        if (mode == 3) {
            assert(reply->stopped_at < reply->refused_close_at && reply->refused_close_at < reply->received_at &&
                   reply->received_at < reply->closed_at);
            printf("reply %llu stopped=%u close_refused=%u received=%u closed=%u\n",
                   (unsigned long long)words[i], reply->stopped_at, reply->refused_close_at,
                   reply->received_at, reply->closed_at);
        }
        settled();
        ++roots; cursors += run.cursor_closes; retried += run.close_attempts - 1;
        self_polls += reply->receive_refused; close_refusals += reply->close_full; reply_refusals += reply->send_refused;
    }
    for (unsigned denial = 1; denial <= 3; ++denial) {
        memset(&run, 0, sizeof run);
        if (denial == 3) run.deny_launch = true; else run.deny_open = denial;
        uint64_t value = 93;
        assert(!vive_dialog_roundtrip(713, &value) && value == 93);
        assert(run.made == denial - 1 && !run.cursor_opens && !run.allocations);
        assert(run.launches == (denial == 3));
        settled();
        ++roots;
    }
    printf("%u roots, %u cursors closed, %u close retries, %u early polls, %u close refusals with resident replies, %u refused replies, %llu live\n",
           roots, cursors, retried, self_polls, close_refusals, reply_refusals, (unsigned long long)rf_cursor_live_for_test());
}
