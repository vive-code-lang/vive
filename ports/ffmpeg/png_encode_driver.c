/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "png_output.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

static size_t workspace;
static void *resident;
static bool deny;

void *png_test_alloc(size_t size)
{
    assert(!resident);
    workspace = size;
    return deny ? NULL : (resident = malloc(size));
}

void png_test_free(void *ptr)
{
    assert(ptr == resident);
    free(ptr);
    resident = NULL;
}

/* File-backed input, with the PNG written to the pipe on stdout. */
int main(int argc, char **argv)
{
    assert(argc == 7 || argc == 8);
    FILE *in = fopen(argv[1], "rb");
    assert(in && !fseek(in, 0, SEEK_END));
    long size = ftell(in);
    assert(size >= 0 && !fseek(in, 0, SEEK_SET));
    uint8_t *raw = malloc((size_t)size + 1);
    assert(raw && fread(raw, 1, size, in) == (size_t)size && !fclose(in));
    uint64_t layout;
    if (!png_output_layout(argv[2], &layout)) {
        free(raw);
        return 1;
    }
    deny = argc == 8 && !strcmp(argv[7], "deny-workspace");
    FILE *out = argc == 8 && !deny ? fopen(argv[1], "rb") : stdout;
    assert(out);
    bool ok = png_output(out, raw, size, strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10),
                         layout, (unsigned)strtoul(argv[5], NULL, 10), strtoul(argv[6], NULL, 10) != 0);
    assert(!resident);
    if (ok)
        fprintf(stderr, "workspace=%zu\n", workspace);
    if (out != stdout)
        assert(!fclose(out));
    free(raw);
    return !ok;
}
