// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_png_file_header(const uint8_t *, size_t, uint64_t *, uint64_t *);
extern bool vive_png_file_decode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

static unsigned attempt, deny, resident;
static void *live[8];
static const uint64_t untouched = UINT64_C(0x19046ba4effacedd);
static const uint8_t guard = 0xa6;

void *png_test_malloc(size_t size)
{
    if (++attempt == deny)
        return NULL;
    void *p = malloc(size);
    assert(p && resident < sizeof(live) / sizeof(live[0]));
    live[resident++] = p;
    return p;
}

void png_test_free(void *p)
{
    if (!p)
        return;
    unsigned i = 0;
    while (i < resident && live[i] != p)
        ++i;
    assert(i < resident);
    live[i] = live[--resident];
    free(p);
}

static void guard_bytes(const uint8_t *data, size_t n)
{
    for (size_t i = 0; i < n; ++i)
        assert(data[i] == guard);
}

int main(int argc, char **argv)
{
    assert(argc == 4);
    FILE *file = fopen(argv[1], "rb");
    assert(file && fseek(file, 0, SEEK_END) == 0);
    long file_size = ftell(file);
    assert(file_size >= 0 && fseek(file, 0, SEEK_SET) == 0);
    size_t n = (size_t)file_size;
    uint8_t *input = malloc(n + 2), *original = malloc(n + 2);
    assert(input && original);
    memset(input, guard, n + 2);
    assert(fread(input + 1, 1, n, file) == n && fclose(file) == 0);
    memcpy(original, input, n + 2);

    size_t width = strtoul(argv[2], NULL, 10), height = strtoul(argv[3], NULL, 10);
    uint64_t w = untouched, h = untouched;
    bool header = vive_png_file_header(input + 1, n, &w, &h);
    if (width)
        assert(header && w == width && h == height);
    if (!header)
        assert(w == untouched && h == untouched);
    assert(memcmp(input, original, n + 2) == 0);

    size_t size = width ? 4 * width * height : 4096;
    uint8_t *out = malloc(size + 18);
    assert(out);
    uint64_t written = untouched;
    memset(out, guard, size + 18);
    attempt = 0;
    bool ok = vive_png_file_decode(input + 1, n, out + 1, size + 16, &written);
    assert(resident == 0);
    unsigned allocations = attempt;
    assert(ok == (width != 0));
    if (ok) {
        assert(written == size);
        guard_bytes(out, 1);
        guard_bytes(out + size + 1, 17);
        assert(fwrite(out + 1, 1, written, stdout) == written);
    } else {
        assert(written == untouched);
        guard_bytes(out, size + 18);
    }
    if (width) {
        memset(out, guard, size + 18);
        written = untouched;
        assert(!vive_png_file_decode(input + 1, n, out + 1, size-1, &written));
        assert(written == untouched);
        guard_bytes(out, size + 18);
        for (deny = 1; deny <= allocations; ++deny) {
            attempt = 0;
            assert(!vive_png_file_decode(input + 1, n, out + 1, size, &written));
            assert(resident == 0 && written == untouched);
            guard_bytes(out, size + 18);
        }
        deny = 0;
        assert(vive_png_file_decode(input + 1, n, out + 1, size, &written));
        assert(written == size);
        guard_bytes(out, 1);
        guard_bytes(out + size + 1, 17);
    }
    if (width == 1 && height == 1) {
        uint64_t alias = untouched;
        assert(!vive_png_file_header(input + 1, n, &alias, &alias) && alias == untouched);
        assert(n >= size);
        assert(!vive_png_file_decode(input + 1, n, input + 1, size, &alias) && alias == untouched);
        memset(out, guard, size + 18);
        assert(!vive_png_file_decode(input + 1, n, out, size + 8, (uint64_t *)(void *)out));
        guard_bytes(out, size + 18);
    }
    assert(memcmp(input, original, n + 2) == 0);
    assert(resident == 0);
    fprintf(stderr, "header=%u allocations=%u\n", (unsigned)header, allocations);
    free(out);
    free(original);
    free(input);
    return 0;
}
