/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

/* Launches and joins run on the parent thread. Exercise the real workers
   while refusing just the selected creation attempt. */
static unsigned attempts, refusal;
static int launch(pthread_t *t, const pthread_attr_t *attr,
                  void *(*worker)(void *), void *arg) {
    if (++attempts == refusal) {
        putchar('X');
        return EAGAIN;
    }
    int rc = pthread_create(t, attr, worker, arg);
    putchar(rc ? '!' : 'L');
    return rc;
}

static int join(pthread_t t, void **result) {
    int rc = pthread_join(t, result);
    putchar(rc ? '!' : 'J');
    return rc;
}

#define pthread_create launch
#define pthread_join join
#include "workers.c"

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    refusal = atoi(argv[1]);
    uint64_t tag = 99, value = 99;
#ifdef PARTITION
    if (argc != 4) return 2;
    uint8_t bytes[] = {7, 0, 0, 0, 0, 0, 0, 8};
    bool ok = vive_run(bytes + 1, 6, atoi(argv[2]), atoi(argv[3]), &tag, &value);
    putchar(' ');
    for (size_t i = 0; i < sizeof bytes; i++) printf("%u", (unsigned)bytes[i]);
#elif defined(PAIR)
    uint64_t high = 99;
    bool ok = vive_run(42, 7, &tag, &value, &high);
    printf(" %" PRIu64, high);
#elif defined(READERS)
    const READERS data[] = {1, 7, 3};
    bool ok = vive_run(data, 3, &tag, &value);
#else
    if (argc != 6) return 2;
    bool ok = vive_run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), &tag, &value);
#endif
    printf(" %d %" PRIu64 " %" PRIu64 "\n", ok, tag, value);
}
