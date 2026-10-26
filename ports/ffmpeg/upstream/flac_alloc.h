/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>

/* Interpose only the checked translation unit's ordinary owner allocation. */
static void *flac_test_calloc(size_t count, size_t size)
{
    static unsigned attempts;
    const char *deny = getenv("VIVE_FLAC_DENY_OWNER");
    if (++attempts == (deny ? strtoul(deny, NULL, 10) : 0)) {
        fputs("owner denied\n", stderr);
        return NULL;
    }
    void *ptr = calloc(count, size);
    if (ptr)
        fputs("owner acquired\n", stderr);
    return ptr;
}
static void flac_test_free(void *ptr)
{
    if (ptr)
        fputs("owner released\n", stderr);
    free(ptr);
}
#define VV_CALLOC flac_test_calloc
#define VV_FREE flac_test_free
