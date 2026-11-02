#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void __real_ring_start(void), __real_ring_stop(void);
extern void *__real_memmove(void *, const void *, size_t);
extern int __real_main(int, char **);
static int active, tail, eligible;
static uint64_t flags;

void __wrap_ring_start(void) {
    active = 1;
    __real_ring_start();
}
void __wrap_ring_stop(void) {
    __real_ring_stop();
    active = 0;
}
void *__wrap_memmove(void *dest, const void *src, size_t n) {
    uintptr_t shift = (uintptr_t)dest - (uintptr_t)src;
    if (active && eligible && n == 65536 && (shift == 8 || shift == 16)) {
        flags++;
        if (tail) {
            memset((unsigned char *)dest + n - shift, 1, shift);
            return dest;
        }
    }
    return __real_memmove(dest, src, n);
}
int __wrap_main(int argc, char **argv) {
    eligible = argc == 4 && strcmp(argv[1], "65536") == 0 && strcmp(argv[2], "1") == 0;
    const char *name = strrchr(argv[0], '/');
    tail = strcmp(name ? name + 1 : argv[0], "tail") == 0;
    int rc = __real_main(argc, argv);
    if (!rc && eligible && flags != strtoull(argv[3], NULL, 10)) {
        fprintf(stderr, "observed %llu flag moves\n", (unsigned long long)flags);
        return 9;
    }
    return rc;
}
