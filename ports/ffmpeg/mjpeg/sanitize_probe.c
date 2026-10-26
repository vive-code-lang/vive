/* Bounds probe for the generated checked decoder. The host owns only I/O and memory. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_mjpeg_decode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t length = (size_t)strtoull(argv[1], NULL, 10);
    size_t capacity = (size_t)strtoull(argv[2], NULL, 10);
    if (capacity > SIZE_MAX - 16) return 2;
    uint8_t *src = malloc(length ? length : 1), *dst = malloc(capacity + 16);
    if (!src || !dst) return 2;
    if (fread(src, 1, length, stdin) != length) return 2;
    memset(dst, 0xa5, capacity + 16);
    const uint64_t untouched = UINT64_C(0xadc0ffee);
    uint64_t written = untouched, consumed = untouched;
    bool ok = vive_mjpeg_decode(src, length, dst + 8, capacity, &written, &consumed);
    int code = ok ? 0 : 1;
    for (size_t i = 0; i < 8; i++) {
        if (dst[i] != 0xa5 || dst[8 + capacity + i] != 0xa5) code = 2;
    }
    if (!ok && (written != untouched || consumed != untouched)) code = 2;
    if (ok && (written > capacity || consumed > length)) code = 2;
    if (code == 0 && (fwrite(&consumed, sizeof consumed, 1, stdout) != 1 ||
                      fwrite(dst + 8, 1, (size_t)written, stdout) != written)) code = 2;
    free(src);
    free(dst);
    return code;
}
