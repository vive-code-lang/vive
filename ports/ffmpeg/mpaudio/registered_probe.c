/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* This link forwards to the same generated sources as the release. The public
   client enables tracing after demuxer discovery, before sending its first packet. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define vive_mpa_header real_vive_mpa_header
#define vive_mp3_side_fields real_vive_mp3_side_fields
#define vive_mp3_reorder real_vive_mp3_reorder
#define vive_mp3_antialias_fixed real_vive_mp3_antialias_fixed
#define vive_mp3_scalefactor_bits real_vive_mp3_scalefactor_bits
#define vive_mp3_scalefactors real_vive_mp3_scalefactors
#define vive_mp3_scalefactors_padded real_vive_mp3_scalefactors_padded
#define vive_mp3_huff_padded real_vive_mp3_huff_padded
#define vive_mp3_huff_try real_vive_mp3_huff_try
#define vive_mp3_exponents real_vive_mp3_exponents
#define vive_mp3_requant_fixed real_vive_mp3_requant_fixed
#define vive_mp3_stereo_fixed real_vive_mp3_stereo_fixed
#define vive_mp3_imdct_fixed real_vive_mp3_imdct_fixed
#define vive_mp3_synth_fixed real_vive_mp3_synth_fixed
#include "adapter_vive.h"
#undef vive_mp3_synth_fixed
#undef vive_mp3_requant_fixed
#undef vive_mp3_stereo_fixed
#undef vive_mp3_imdct_fixed
#undef vive_mp3_scalefactor_bits
#undef vive_mp3_scalefactors
#undef vive_mp3_scalefactors_padded
#undef vive_mp3_huff_padded
#undef vive_mp3_huff_try
#undef vive_mp3_exponents
#undef vive_mpa_header
#undef vive_mp3_side_fields
#undef vive_mp3_reorder
#undef vive_mp3_antialias_fixed

static int active, frame_number, fault_frame, frame_exponents, frame_slots;
static uint64_t synth_strides[3];
static const char *failure;
static uint64_t books[34], padded_books[34], padded_scales;
void mpa_probe_begin(void) {
    const char *frame = getenv("VIVE_MPA_FAIL_FRAME");
    active = 1;
    failure = getenv("VIVE_MPA_FAIL");
    fault_frame = frame ? atoi(frame) : 0;
}
void mpa_probe_end(void) {
    if (synth_strides[1] || synth_strides[2])
        fprintf(stderr,"SYNTH %llu %llu\n",(unsigned long long)synth_strides[1],(unsigned long long)synth_strides[2]);
    if (padded_scales) fprintf(stderr,"PADDED_SCALE %llu\n",(unsigned long long)padded_scales);
    for (int b=0;b<34;++b)
        if (books[b] || padded_books[b])
            fprintf(stderr,"BOOK %d %llu %llu\n",b,(unsigned long long)books[b],(unsigned long long)padded_books[b]);
}

static int fault(const char *name) {
    return active && failure && (!fault_frame || fault_frame == frame_number) && !strcmp(failure, name);
}

bool vive_mpa_header(const uint8_t *p, size_t n, uint8_t *i, size_t cap, uint64_t *bytes) {
    if (active) { ++frame_number; frame_exponents=frame_slots=0; fprintf(stderr,"CALL H\n"); }
    if (fault("header")) return false;
    bool ok = real_vive_mpa_header(p,n,i,cap,bytes);
    if (ok && active) fprintf(stderr,"HEADER %zu %llu\n",n,(unsigned long long)*bytes);
    if (ok && fault("frame-count")) *bytes = UINT64_C(1) << 40;
    return ok;
}
bool vive_mp3_side_fields(const uint8_t *p, size_t n, uint8_t *rows, size_t cap, uint64_t rate,
                          uint64_t channels, uint64_t mode, uint64_t crc, uint64_t limit, uint64_t *end, uint64_t *back,
                          uint64_t *reason, uint64_t *cursor, uint64_t *complete) {
    if (active) fprintf(stderr,"CALL S\n");
    if (fault("side")) return false;
    bool ok = real_vive_mp3_side_fields(p,n,rows,cap,rate,channels,mode,crc,limit,end,back,reason,cursor,complete);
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

bool vive_mp3_scalefactor_bits(uint64_t lsf, uint64_t sf, uint64_t block, uint64_t mix,
                               uint64_t scfsi, uint64_t intensity, uint64_t *bits) {
    if (active) fprintf(stderr,"CALL P\n");
    if (fault("scale-plan")) return false;
    bool ok = real_vive_mp3_scalefactor_bits(lsf,sf,block,mix,scfsi,intensity,bits);
    if (ok && fault("scale-bits")) *bits = UINT64_MAX;
    return ok;
}
bool vive_mp3_scalefactors(const uint8_t *src,size_t n,const uint8_t *prev,size_t pn,uint8_t *dst,size_t cap,
                           uint64_t pos,uint64_t part,uint64_t lsf,uint64_t sf,uint64_t block,uint64_t mix,
                           uint64_t scfsi,uint64_t intensity,uint64_t initial,uint64_t *next,uint64_t *pre) {
    if (active) fprintf(stderr,"CALL C\n");
    if (fault("scale")) return false;
    bool ok = real_vive_mp3_scalefactors(src,n,prev,pn,dst,cap,pos,part,lsf,sf,block,mix,
                                        scfsi,intensity,initial,next,pre);
    if (ok && active) fprintf(stderr,"SCALE %llu %llu %llu %llu %llu %llu\n",
        (unsigned long long)lsf,(unsigned long long)block,(unsigned long long)mix,
        (unsigned long long)scfsi,(unsigned long long)intensity,(unsigned long long)(*next-pos));
    if (ok && fault("scale-next")) *next = UINT64_MAX;
    if (ok && fault("scale-preflag")) *pre = 2;
    return ok;
}
bool vive_mp3_scalefactors_padded(const uint8_t *src, size_t n, const uint8_t *prev, size_t pn,
                                 uint8_t *dst, size_t cap, uint64_t pos, uint64_t lsf, uint64_t sf,
                                 uint64_t block, uint64_t mix, uint64_t scfsi, uint64_t intensity,
                                 uint64_t initial, uint64_t limit, uint64_t *next, uint64_t *pre) {
    if (active) ++padded_scales;
    return real_vive_mp3_scalefactors_padded(src,n,prev,pn,dst,cap,pos,lsf,sf,block,mix,scfsi,
                                             intensity,initial,limit,next,pre);
}
bool vive_mp3_huff_padded(const uint8_t *src, size_t n, uint64_t pos, uint64_t cap, uint64_t book,
                         uint64_t *next, uint64_t *values) {
    if (active) ++padded_books[book];
    return real_vive_mp3_huff_padded(src,n,pos,cap,book,next,values);
}
bool vive_mp3_huff_try(const uint8_t *src,size_t n,uint64_t pos,uint64_t limit,uint64_t book,
                       uint64_t *complete,uint64_t *next,uint64_t *values) {
    if (active) ++books[book];
    if ((book < 32 && fault("huff-pair")) || (book >= 32 && fault("huff-quad"))) return false;
    bool ok = real_vive_mp3_huff_try(src,n,pos,limit,book,complete,next,values);
    if (ok && fault("huff-complete")) *complete = 2;
    if (ok && fault("huff-next")) *next = UINT64_MAX;
    if (ok && fault("huff-symbol")) *values = UINT64_MAX;
    if (ok && fault("huff-lane")) *values = book < 32 ? 8207 : 2;
    if (ok && book < 32 && fault("huff-pair-lane")) *values = (uint16_t)-8207;
    if (ok && fault("huff-incomplete-count")) { *complete=0; *next=UINT64_MAX; }
    return ok;
}
bool vive_mp3_exponents(const uint8_t *sf,size_t sf_n,uint8_t *dst,size_t n,uint64_t rate,
                        uint64_t block,uint64_t mixed,uint64_t gain,uint64_t scale,uint64_t pre,
                        uint64_t g0,uint64_t g1,uint64_t g2,uint64_t big,uint64_t *written) {
    if (active) { ++frame_exponents; fprintf(stderr,"CALL E\n"); }
    if (fault("exponents")) return false;
    bool ok=real_vive_mp3_exponents(sf,sf_n,dst,n,rate,block,mixed,gain,scale,pre,g0,g1,g2,big,written);
    if (ok && fault("exponents-count")) *written = UINT64_MAX;
    return ok;
}

bool vive_mp3_requant_fixed(const uint8_t *q,size_t nq,const uint8_t *ex,size_t ne,const uint8_t *small,size_t ns,
                            const uint8_t *shifts,size_t nh,const uint8_t *mant,size_t nm,uint8_t *work,size_t nw,
                            uint8_t *out,size_t no,uint64_t pairs,uint64_t endian,uint64_t *count) {
    if (active) fprintf(stderr,"CALL Q\n");
    if (fault("requant")) return false;
    bool ok=real_vive_mp3_requant_fixed(q,nq,ex,ne,small,ns,shifts,nh,mant,nm,work,nw,out,no,pairs,endian,count);
    if (ok && fault("requant-count")) *count=575;
    return ok;
}
bool vive_mp3_stereo_fixed(uint8_t *l,size_t nl,uint8_t *r,size_t nr,const uint8_t *sf,size_t nf,
                           uint64_t rate,uint64_t block,uint64_t mix,uint64_t lsf,uint64_t comp,uint64_t mode,
                           uint64_t big,uint64_t *lines) {
    if (active) fprintf(stderr,"CALL T\n");
    if (fault("stereo")) return false;
    bool ok=real_vive_mp3_stereo_fixed(l,nl,r,nr,sf,nf,rate,block,mix,lsf,comp,mode,big,lines);
    if (ok && active) fprintf(stderr,"STEREO %llu %llu\n",(unsigned long long)mode,(unsigned long long)*lines);
    if (ok && fault("stereo-lines")) *lines=577;
    return ok;
}
bool vive_mp3_imdct_fixed(uint8_t *h,size_t nh,uint8_t *overlap,size_t nv,uint8_t *out,size_t no,
                          const uint8_t *wins,size_t ns,uint8_t *temp,size_t nt,uint64_t block,
                          uint64_t mix,uint64_t big,uint64_t *bands) {
    if (active) fprintf(stderr,"CALL I\n");
    if (fault("imdct") || (!frame_exponents && fault("imdct-concealed"))) return false;
    bool ok=real_vive_mp3_imdct_fixed(h,nh,overlap,nv,out,no,wins,ns,temp,nt,block,mix,big,bands);
    if (ok && active) fprintf(stderr,"IMDCT %llu %u\n",(unsigned long long)*bands,!frame_exponents);
    if (ok && fault("imdct-bands")) *bands=33;
    return ok;
}

bool vive_mp3_synth_fixed(const uint8_t *band,size_t nb,uint8_t *history,size_t nh,uint8_t *scratch,size_t nt,
                          uint8_t *pcm,size_t np,uint64_t offset,uint64_t dither,uint64_t stride,uint64_t big,
                          uint64_t *next,uint64_t *residual) {
    if (active) { ++synth_strides[stride]; ++frame_slots; }
    if (fault("synthesis") || (frame_slots==3 && fault("synthesis-late"))) return false;
    bool ok=real_vive_mp3_synth_fixed(band,nb,history,nh,scratch,nt,pcm,np,offset,dither,stride,big,next,residual);
    if (ok && fault("synthesis-offset")) *next=1;
    if (ok && fault("synthesis-residual")) *residual=UINT64_C(1)<<40;
    return ok;
}
