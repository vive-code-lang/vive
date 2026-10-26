/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Standalone probe and refusal witness. File I/O and formatting live here;
   all element, stream and packet decisions are made by the four Vive exports. */
#include "matroska.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void row(FILE *out, const char *tag, const uint64_t *words, unsigned count)
{
    fputs(tag, out);
    for (unsigned i = 0; i < count; i++) fprintf(out, " %" PRIu64, words[i]);
    fputc('\n', out);
}

static bool refused(const char *stage, const uint64_t *outputs, size_t count)
{
    for (size_t i = 0; i < count; i++)
        if (outputs[i] != UINT64_C(0xa5a5a5a5a5a5a5a5)) {
            fprintf(stderr, "published an output during %s refusal\n", stage);
            abort();
        }
    fprintf(stderr, "%s refused with all %zu outputs untouched\n", stage, count);
    return false;
}

static bool probe(const uint8_t *src, size_t len, FILE *out)
{
    uint64_t h[7], selected[2], t[8], p[10];
    memset(h, 0xa5, sizeof(h));
    if (!vive_mkv_open(src,len,h,h+1,h+2,h+3,h+4,h+5,h+6)) return refused("header",h,7);
    row(out,"header",h,7);
    memset(selected, 0xa5, sizeof(selected));
    if (!vive_mkv_select(src,len,h[1],h[2],selected,selected+1)) return refused("selection",selected,2);
    row(out,"selected",selected,2);
    uint64_t cursor = h[1];
    for (;;) {
        memset(t, 0xa5, sizeof(t));
        if (!vive_mkv_track(src,len,cursor,h[2],t,t+1,t+2,t+3,t+4,t+5,t+6,t+7))
            return refused("track",t,8);
        if (!t[1]) break;
        row(out,"track",t,8);
        cursor = t[0];
    }
    cursor = h[4];
    uint64_t bound = 0, base = 0;
    for (;;) {
        memset(p, 0xa5, sizeof(p));
        if (!vive_mkv_packet(src,len,h[0],cursor,bound,base,selected[0],selected[1],h[1],h[2],
                             p,p+1,p+2,p+3,p+4,p+5,p+6,p+7,p+8,p+9))
            return refused("packet",p,10);
        if (!p[3]) return !ferror(out);
        row(out,"packet",p,10);
        cursor = p[0]; bound = p[1]; base = p[2];
    }
}

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    FILE *src = strcmp(argv[1], "-") ? fopen(argv[1], "rb") : stdin;
    FILE *report = tmpfile();
    uint8_t *bytes = NULL, block[65536];
    size_t used = 0, cap = 0, n;
    int status = 1;
    if (!src || !report) goto done;
    while ((n = fread(block, 1, sizeof(block), src)) != 0) {
        if (n > SIZE_MAX - used) goto done;
        if (used+n > cap) {
            cap = cap <= SIZE_MAX/2 ? cap*2 : SIZE_MAX;
            if (cap < used+n) cap = used+n;
            uint8_t *larger = realloc(bytes, cap);
            if (!larger) goto done;
            bytes = larger;
        }
        memcpy(bytes+used, block, n);
        used += n;
    }
    if (ferror(src) || !probe(bytes,used,report) || fseek(report,0,SEEK_SET)) goto done;
    while ((n = fread(block,1,sizeof(block),report)) != 0)
        if (fwrite(block,1,n,stdout) != n) goto done;
    status = ferror(report) || fflush(stdout) != 0;
done:
    free(bytes);
    if (src && src != stdin) fclose(src);
    if (report) fclose(report);
    return status;
}
