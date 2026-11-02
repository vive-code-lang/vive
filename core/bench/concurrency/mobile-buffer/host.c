/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include "vive_core.h"
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_files(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_closed_file(uint64_t, uint64_t *);
bool vive_scalar_workers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

struct observation { int fd; uint64_t kind, value; ino_t inode; pthread_t creator; bool open; };
static struct observation files[2];
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static void *allocated[2];
static uintptr_t attempted[3], sent[2], received[2], freed[2];
static unsigned alloc_calls, allocations, frees, open_calls, made, closed, cross_thread;
static unsigned tries, accepted, takes, refused, starts, joins;
static unsigned deny_alloc, deny_open, deny_read, deny_launch, hold_receiver;

void *audit_realloc(void *old, size_t bytes) {
    assert(!old && bytes == 2 * sizeof(uint64_t));
    pthread_mutex_lock(&lock);
    void *p = ++alloc_calls == deny_alloc ? NULL : realloc(old, bytes);
    if (p) { assert(allocations < 2); allocated[allocations++] = p; }
    pthread_mutex_unlock(&lock);
    return p;
}
void audit_free(void *p) {
    if (!p) return;
    pthread_mutex_lock(&lock);
    unsigned i = 0;
    while (i < allocations && allocated[i] != p) ++i;
    assert(i < allocations && frees < 2);
    allocated[i] = NULL; freed[frees++] = (uintptr_t)p;
    free(p);
    pthread_mutex_unlock(&lock);
}

bool mobile_test_open(uint64_t kind, uint64_t value, uint64_t *result) {
    pthread_mutex_lock(&lock);
    if (++open_calls == deny_open) { pthread_mutex_unlock(&lock); return false; }
    int ends[2];
    int status = kind == 0 ? pipe2(ends, O_CLOEXEC) : socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, ends);
    assert(!status && write(ends[1], &value, sizeof value) == sizeof value && !close(ends[1]));
    struct stat st;
    assert(!fstat(ends[0], &st) && made < 2);
    assert(kind == 0 ? S_ISFIFO(st.st_mode) : S_ISSOCK(st.st_mode));
    files[made++] = (struct observation){ends[0], kind, value, st.st_ino, pthread_self(), true};
    *result = (uint64_t)ends[0];
    pthread_mutex_unlock(&lock);
    return true;
}

bool mobile_test_read_close(uint64_t raw, uint64_t *value) {
    int fd = (int)raw;
    pthread_mutex_lock(&lock);
    unsigned i = 0;
    while (i < made && (!files[i].open || files[i].fd != fd)) ++i;
    assert(i < made);
    struct stat st;
    assert(!fstat(fd, &st) && st.st_ino == files[i].inode);
    cross_thread += !pthread_equal(files[i].creator, pthread_self());
    bool ok = ++closed != deny_read;
    if (ok) {
        assert(read(fd, value, sizeof *value) == sizeof *value && *value == files[i].value);
        assert(!close(fd));
    } else {
        assert(!close(fd));
        assert(read(fd, value, sizeof *value) == -1 && errno == EBADF);
        *value = 0;
    }
    assert(fcntl(fd, F_GETFD) == -1 && errno == EBADF);
    files[i].open = false;
    pthread_mutex_unlock(&lock);
    return ok;
}

bool __real_vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
bool __wrap_vv_owned_channel_send(uint64_t id, vv_buffer data, uint64_t wait) {
    assert(data.len == 1 && data.cap == 1);
    uintptr_t backing = (uintptr_t)data.data;
    pthread_mutex_lock(&lock);
    assert(tries < 3); attempted[tries++] = backing;
    pthread_mutex_unlock(&lock);
    bool ok = __real_vv_owned_channel_send(id, data, wait);
    pthread_mutex_lock(&lock);
    if (ok) { assert(accepted < 2); sent[accepted++] = backing; }
    else { ++refused; pthread_cond_broadcast(&changed); }
    pthread_mutex_unlock(&lock);
    return ok;
}

bool __real_vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
bool __wrap_vv_owned_channel_receive(uint64_t id, vv_buffer *out, uint64_t wait) {
    pthread_mutex_lock(&lock);
    while (hold_receiver && !refused) pthread_cond_wait(&changed, &lock);
    pthread_mutex_unlock(&lock);
    bool ok = __real_vv_owned_channel_receive(id, out, wait);
    if (ok) {
        assert(out->len == 1 && out->cap == 1);
        pthread_mutex_lock(&lock);
        assert(takes < 2); received[takes++] = (uintptr_t)out->data;
        pthread_mutex_unlock(&lock);
    }
    return ok;
}

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __wrap_pthread_create(pthread_t *id, const pthread_attr_t *attr, void *(*work)(void *), void *arg) {
    if (deny_launch) return EAGAIN;
    int status = __real_pthread_create(id, attr, work, arg);
    if (!status) ++starts;
    return status;
}
int __real_pthread_join(pthread_t, void **);
int __wrap_pthread_join(pthread_t id, void **result) {
    int status = __real_pthread_join(id, result);
    if (!status) ++joins;
    return status;
}

static void begin(unsigned alloc, unsigned open_fd, unsigned read_fd, unsigned launch, unsigned force) {
    assert(allocations == frees && made == closed && starts == joins && accepted == takes);
    for (unsigned i = 0; i < takes; ++i) assert(sent[i] == received[i]);
    alloc_calls = allocations = frees = open_calls = made = closed = cross_thread = 0;
    tries = accepted = takes = refused = starts = joins = 0;
    deny_alloc = alloc; deny_open = open_fd; deny_read = read_fd; deny_launch = launch; hold_receiver = force;
}

int main(void) {
    unsigned cases = 0, physical = 0, crossings = 0;
    const uint64_t values[] = {0, 713, UINT64_MAX};
    for (unsigned swapped = 0; swapped < 2; ++swapped) {
        for (unsigned i = 0; i < 3; ++i) {
            for (unsigned j = 0; j < 3; ++j) {
                const uint64_t a = values[i], mask = values[j];
                uint64_t x = 93, y = 94;
                begin(0, 0, 0, 0, 0);
                assert(vive_scalar_workers(swapped, a, mask, mask, a, &x, &y));
                assert(x == (a ^ mask) && y == ((mask + 1) ^ a));
                assert(starts == 1 && joins == 1 && !allocations);
            }
        }
    }
    puts("18 scalar worker calls, both arm orders, immutable and mutable arguments");
    const unsigned failures[][4] = {{0,0,0,0}, {1,0,0,0}, {2,0,0,0}, {0,1,0,0},
        {0,2,0,0}, {0,0,1,0}, {0,0,2,0}, {0,0,0,1}};
    for (unsigned v = 0; v < 3; ++v) {
        uint64_t first = values[v], second = ~first;
        for (unsigned i = 0; i < sizeof failures / sizeof *failures; ++i) {
            const unsigned *f = failures[i];
            begin(f[0], f[1], f[2], f[3], !f[0] && !f[1] && !f[3]);
            uint64_t x = 93, y = 94;
            bool ok = vive_files(first, second, &x, &y);
            assert(ok == (i == 0) && x == (ok ? first : 93) && y == (ok ? (second ^ 1) : 94));
            unsigned expected = f[3] || f[0] == 1 || f[1] == 1 ? 0 : f[0] == 2 || f[1] == 2 ? 1 : 2;
            assert(made == expected && cross_thread == expected && accepted == expected && starts == !f[3]);
            if (hold_receiver) assert(tries == 3 && refused == 1 && attempted[1] == attempted[2]);
            physical += closed; crossings += cross_thread; ++cases;
        }
        begin(0,0,0,0,0);
        uint64_t x = 93;
        assert(vive_closed_file(first, &x) && x == (first ^ 1));
        assert(made == 1 && closed == 1 && !cross_thread && refused == 1 && !accepted);
        assert(frees == 1 && freed[0] == attempted[0]);
        physical += closed; ++cases;
    }
    begin(0,0,0,0,0);
    printf("%u cases, %u actual pipes/sockets closed once, %u settled on a different worker\n", cases, physical, crossings);
}
