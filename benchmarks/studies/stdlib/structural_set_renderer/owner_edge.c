/* Deny a real 16-byte libc allocation in the original 33-record set call. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void *__libc_malloc(size_t);
extern void __libc_free(void *);
extern bool vive_owned_set(uint64_t n, uint64_t reserved, uint64_t *digest);

static bool active, denied;
static size_t deny, attempts, live;
static void *payloads[101];

void *malloc(size_t bytes) {
    if (!active || bytes != 16) return __libc_malloc(bytes);
    if (attempts == sizeof(payloads) / sizeof(*payloads)) abort();
    ++attempts;
    if (attempts == deny) {
        denied = true;
        return NULL;
    }
    void *p = __libc_malloc(bytes);
    payloads[attempts - 1] = p;
    live += p != NULL;
    return p;
}

void free(void *p) {
    if (active && p) {
        for (size_t i = 0; i < attempts; ++i) {
            if (payloads[i] == p) {
                payloads[i] = NULL;
                --live;
                break;
            }
        }
    }
    __libc_free(p);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    uint64_t digest = UINT64_MAX;
    deny = strtoull(argv[2], NULL, 10);
    active = true;
    bool accepted = vive_owned_set(33, strtoull(argv[1], NULL, 10), &digest);
    active = false;
    printf("%u %" PRIu64 " %zu %u %zu\n", accepted, digest, attempts, denied, live);
    return 0;
}
