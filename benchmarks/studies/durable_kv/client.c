// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// One Python thread calls kv_batch per client. No interpreter work in the loop.
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <time.h>
#include <unistd.h>

struct sample {
    const uint8_t *request;
    uint8_t *response;
    size_t request_size, response_size;
    uint64_t start, end;
};

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int kv_batch(int fd, struct sample *trace, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        struct sample *s = &trace[i];
        s->start = now();
        for (size_t at = 0; at < s->request_size;) {
            ssize_t n = write(fd, s->request + at, s->request_size - at);
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0) return n ? errno : EIO;
            at += n;
        }
        for (size_t at = 0; at < s->response_size;) {
            ssize_t n = read(fd, s->response + at, s->response_size - at);
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0) return n ? errno : EIO;
            at += n;
            if (at >= 12 && 12u + s->response[2] + (s->response[3] << 8) != s->response_size)
                return EPROTO;
        }
        s->end = now();
    }
    return 0;
}
