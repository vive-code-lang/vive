#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef bool procedure(uint64_t, uint64_t *);
extern procedure original, zero_shortcut, direct_output;
static unsigned fail_at, requests, acquisitions, releases;

void *data_resize(void *old, size_t bytes) {
    assert(!old);
    if (++requests == fail_at) return NULL;
    void *p = realloc(old, bytes);
    if (p) ++acquisitions;
    return p;
}

void data_free(void *p) {
    if (p) ++releases;
    free(p);
}

int main(void) {
    procedure *arms[] = { original, zero_shortcut, direct_output };
    unsigned checked = 0;
    for (unsigned depth = 0; depth <= 8; ++depth) {
        for (unsigned fail = 0; fail <= depth; ++fail) {
            uint64_t wanted_word = 0;
            bool wanted_status = false;
            unsigned wanted_count = 0;
            for (unsigned arm = 0; arm < 3; ++arm) {
                requests = acquisitions = releases = 0;
                fail_at = fail;
                uint64_t word = UINT64_MAX;
                bool status = arms[arm](depth, &word);
                assert(acquisitions == releases);
                if (arm == 0) {
                    wanted_status = status;
                    wanted_word = word;
                    wanted_count = acquisitions;
                } else {
                    assert(status == wanted_status && word == wanted_word && acquisitions == wanted_count);
                }
            }
            ++checked;
        }
    }
    printf("%u fault positions matched on three arms\n", checked);
}
