/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avstring.h"
#include "libavutil/mem.h"
#include <stdio.h>
#include <string.h>

int main(void)
{
    const size_t capacities[] = {0, 1, 3, 4, 6, 12, 64};
    for (size_t i = 0; i < sizeof(capacities) / sizeof(*capacities); i++) {
        char dst[64];
        int used = -1;
        memset(dst, '!', sizeof(dst));
        memcpy(dst, "abc", 4);
        size_t n = av_strlcatf(dst, capacities[i], "%s:%06d%n", "Xy", -73, &used);
        printf("%zu %d ", n, used);
        for (size_t j = 0; j < sizeof(dst); j++)
            printf("%02x", (unsigned char)dst[j]);
        putchar('\n');
    }
    int consumed = -1;
    char *s = av_asprintf("%s:%06d%n", "Xy", -73, &consumed);
    if (!s || strcmp(s, "Xy:-00073") || consumed != 9)
        return 1;
    av_free(s);
    return 0;
}
