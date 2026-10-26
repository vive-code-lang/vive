/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only allocator and caller of the standalone FLAC reader. */
#define _POSIX_C_SOURCE 200809L
#include "flac_stream.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static void *live[16];
static unsigned attempts, deny, acquired, released;

static size_t slot(void *p) {
    for (size_t i = 0; i < sizeof live / sizeof *live; ++i)
        if (live[i] == p) return i;
    abort();
}

/* Only flac_stream.c calls these functions. A denied realloc keeps the
   existing pointer live. Successful realloc transfers its original slot. */
void *probe_realloc(void *p, size_t n) {
    if (++attempts == deny) return NULL;
    size_t i = slot(p);
    bool fresh = p == NULL;
    void *result = realloc(p, n);
    if (result) {
        live[i] = result;
        acquired += fresh;
    }
    return result;
}

void *probe_malloc(size_t n) { return probe_realloc(NULL, n); }

void probe_free(void *p) {
    if (!p) return;
    live[slot(p)] = NULL;
    ++released;
    free(p);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    bool handoff = !strcmp(argv[1], "handoff");
    deny = (unsigned)strtoul(argv[2], NULL, 10);
    struct FlacReader r, initial;
    memset(&r, 0xb5, sizeof r);
    memcpy(&initial, &r, sizeof r);
    unsigned frames = 0;
    bool ok = flac_reader_open(&r, stdin);
    if (!ok) {
        assert(!memcmp(&r, &initial, sizeof r));
    } else {
        for (;;) {
            static const uint8_t sentinel;
            const uint8_t *pcm = &sentinel;
            size_t size = SIZE_MAX;
            ok = flac_reader_frame(&r, &pcm, &size);
            if (!ok) {
                assert(pcm == &sentinel && size == SIZE_MAX);
                break;
            }
            if (!size) {
                assert(!pcm);
                break;
            }
            ++frames;
            assert(fwrite(pcm, 1, size, stdout) == size && !fflush(stdout));
            if (handoff && r.declared && r.samples == r.declared) {
                /* The succeeding reader has only the raw descriptor. */
                char next[8];
                for (size_t n = 0; n < sizeof next;) {
                    ssize_t got = read(r.fd, next + n, sizeof next - n);
                    assert(got > 0);
                    n += (size_t)got;
                }
                assert(!memcmp(next, "sentinel", sizeof next));
                break;
            }
        }
        flac_reader_close(&r);
    }
    for (size_t i = 0; i < sizeof live / sizeof *live; ++i) assert(!live[i]);
    assert(acquired == released);
    fprintf(stderr, "%u %u %u %u\n", attempts, acquired, released, frames);
    return ok ? 0 : 1;
}
