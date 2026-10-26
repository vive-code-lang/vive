/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* This link forwards to the same generated sources as the release. The public
   client enables tracing after demuxer discovery, before sending its first packet. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define vive_mpa_header real_vive_mpa_header
#define vive_mp3_side_info real_vive_mp3_side_info
#define vive_mp3_reorder real_vive_mp3_reorder
#define vive_mp3_antialias_fixed real_vive_mp3_antialias_fixed
#include "adapter_vive.h"
#undef vive_mpa_header
#undef vive_mp3_side_info
#undef vive_mp3_reorder
#undef vive_mp3_antialias_fixed

static int active, frame_number;
void mpa_probe_begin(void) { active = 1; }

static int fault(const char *name) {
    const char *f = getenv("VIVE_MPA_FAIL");
    const char *frame = getenv("VIVE_MPA_FAIL_FRAME");
    return active && (!frame || atoi(frame) == frame_number) && f && !strcmp(f, name);
}

bool vive_mpa_header(const uint8_t *p, size_t n, uint8_t *i, size_t cap, uint64_t *bytes) {
    if (active) { ++frame_number; fprintf(stderr,"CALL H\n"); }
    if (fault("header")) return false;
    bool ok = real_vive_mpa_header(p,n,i,cap,bytes);
    if (ok && active) fprintf(stderr,"HEADER %zu %llu\n",n,(unsigned long long)*bytes);
    if (ok && fault("frame-count")) *bytes = UINT64_C(1) << 40;
    return ok;
}
bool vive_mp3_side_info(const uint8_t *p, size_t n, uint8_t *rows, size_t cap, uint64_t *end, uint64_t *back) {
    if (active) fprintf(stderr,"CALL S\n");
    if (fault("side")) return false;
    bool ok = real_vive_mp3_side_info(p,n,rows,cap,end,back);
    if (ok && active) fprintf(stderr,"SIDE %llu %llu\n",(unsigned long long)*end,(unsigned long long)*back);
    if (ok && fault("side-offset")) *end = UINT64_C(1) << 40;
    if (ok && fault("backstep")) *back = 513;
    return ok;
}
bool vive_mp3_reorder(uint8_t *h, size_t n, uint8_t *s, size_t cap,
                      uint64_t rate, uint64_t block, uint64_t mixed, uint64_t *count) {
    if (active) fprintf(stderr,"CALL R\n");
    if (fault("reorder") || (block == 2 && fault("short-reorder"))) return false;
    bool ok = real_vive_mp3_reorder(h,n,s,cap,rate,block,mixed,count);
    if (ok && active) fprintf(stderr,"REORDER %llu %llu %llu\n",(unsigned long long)block,
                              (unsigned long long)mixed,(unsigned long long)*count);
    return ok;
}
bool vive_mp3_antialias_fixed(uint8_t *h, size_t n, uint64_t block, uint64_t mixed, uint64_t big, uint64_t *count) {
    if (active) fprintf(stderr,"CALL A\n");
    if (fault("antialias")) return false;
    bool ok = real_vive_mp3_antialias_fixed(h,n,block,mixed,big,count);
    if (ok && active) fprintf(stderr,"ALIAS %llu %llu %llu\n",(unsigned long long)block,
                              (unsigned long long)mixed,(unsigned long long)*count);
    return ok;
}
