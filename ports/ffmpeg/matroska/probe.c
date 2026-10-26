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

static bool header(void *ctx, const uint64_t h[7], const uint64_t selected[2])
{
    row(ctx,"header",h,7); row(ctx,"selected",selected,2); return !ferror(ctx);
}

static bool track(void *ctx, const uint64_t t[18])
{
    row(ctx,"track",t,13);
    if (t[9]==VIVE_MKV_AAC || t[9]==VIVE_MKV_OPUS) {
        const uint64_t clock[]={t[1],t[13],t[14],t[15]};
        row(ctx,"delay",clock,4);
    }
    if (t[16] || t[9]==VIVE_MKV_OPUS) {
        const uint64_t seek[]={t[1],t[16],t[17]};
        row(ctx,"preroll",seek,3);
    }
    return !ferror(ctx);
}

static bool frame(void *ctx, const uint64_t b[12], const uint64_t f[8])
{
    const uint64_t report[] = {b[0],b[1],b[2],b[3],f[2],b[5],b[6],f[0],f[1],b[9],f[3],b[10]};
    row(ctx,"packet",report,12);
    if (f[7]) {
        const uint64_t coded[]={b[3],f[0],f[7]};
        row(ctx,"coded",coded,3);
    }
    if (f[6]) {
        const uint64_t trim[]={b[3],f[0],f[4],f[5],b[11]};
        row(ctx,"trim",trim,5);
    }
    if (f[4]) {
        const uint64_t skip[]={b[3],f[0],f[4]};
        row(ctx,"skip",skip,3);
    }
    return !ferror(ctx);
}

static bool stream_header(void *ctx,const uint8_t *src,size_t n,const uint64_t h[7],const uint64_t picked[2])
{
    (void)src; (void)n;
    return header(ctx,h,picked);
}
static bool stream_frame(void *ctx,const uint8_t *src,size_t n,const uint64_t b[12],const uint64_t f[8])
{
    (void)src; (void)n;
    return frame(ctx,b,f);
}

int main(int argc, char **argv)
{
    bool all=false, streaming=false;
    for (int i=1;i+1<argc;i++) {
        if (!strcmp(argv[i],"--all") && !all) all=true;
        else if (!strcmp(argv[i],"--stream") && !streaming) streaming=true;
        else return 2;
    }
    if (argc<2) return 2;
    const char *path = argv[argc-1];
    FILE *src = strcmp(path,"-") ? fopen(path,"rb") : stdin;
    FILE *report = tmpfile();
    uint8_t *bytes = NULL, block[65536];
    size_t used = 0, cap = 0, n;
    int status = 1;
    if (!src || !report) goto done;
    const char *failure;
    if (streaming) {
        const struct ViveMkvBorrowVisitor visitor={stream_header,track,stream_frame};
        failure=vive_mkv_visit_stream(src,all,&visitor,report);
    } else {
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
        if (ferror(src)) goto done;
        const struct ViveMkvVisitor visitor = {header,track,frame};
        failure = (all ? vive_mkv_visit_all : vive_mkv_visit)(bytes,used,&visitor,report);
    }
    if (failure) {
        fprintf(stderr,"%s refused with all outputs untouched\n",failure);
        goto done;
    }
    if (fseek(report,0,SEEK_SET)) goto done;
    while ((n = fread(block,1,sizeof(block),report)) != 0)
        if (fwrite(block,1,n,stdout) != n) goto done;
    status = ferror(report) || fflush(stdout) != 0;
done:
    free(bytes);
    if (src && src != stdin) fclose(src);
    if (report) fclose(report);
    return status;
}
