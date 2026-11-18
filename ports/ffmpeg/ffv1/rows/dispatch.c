/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ffv1_rows_vive.h"

/* Diagnostic relink only. Every accepted call delegates to the same generated
 * body as the release. The row bodies report their completed residual count. */
enum { PUT, GET, PREDICT, DIFFERENCE, RESTORE, COUNT, CRC, TAIL, SEAL, OPS };
static const char *const name[OPS]={"put","get","range_predict","range_difference","range_restore","count","crc","tail","seal"};
static atomic_uint_fast64_t calls[OPS][20], symbols[2][20];
static const char *refusal;
static bool enter(int op,unsigned bits)
{
    atomic_fetch_add(&calls[op][bits],1);
    return !(refusal && !strcmp(refusal,name[op]));
}
static void finish(void)
{
    for (int op=0;op<OPS;++op)
        for (int b=0;b<20;++b) {
            uint64_t n=atomic_load(&calls[op][b]);
            if (n) fprintf(stderr,"FFV1_ROWS %s %d %llu\n",name[op],b,(unsigned long long)n);
        }
    for (int b=1;b<20;++b) {
        uint64_t put=atomic_load(&symbols[PUT][b]), get=atomic_load(&symbols[GET][b]);
        if (put||get) fprintf(stderr,"FFV1_RICE %d %llu %llu\n",b,(unsigned long long)put,(unsigned long long)get);
    }
}
__attribute__((constructor)) static void start(void)
{
    refusal=getenv("VIVE_FFV1_ROWS_REFUSE");
    atexit(finish);
}

#define RO(x) const uint8_t *x, size_t x##_len
#define RW(x) uint8_t *x, size_t x##_len
#define AREA(x) x,x##_len
#define WORD uint64_t

bool ffv1_actual_line_put(RO(row),RO(top),RO(old),RO(q),RW(bank),RW(dst),WORD w,WORD cell,WORD big,WORD bits,
                          WORD start,WORD run,WORD *end,WORD *next,WORD *n);
bool ffv1_actual_packet_line_get(RW(row),RO(top),RO(q),RW(bank),RO(src),WORD w,WORD cell,WORD big,WORD bits,
                          WORD start,WORD stop,WORD limit,WORD run,WORD *end,WORD *next,WORD *n,WORD *complete);
bool vive_ffv1_line_put(RO(row),RO(top),RO(old),RO(q),RW(bank),RW(dst),WORD w,WORD cell,WORD big,WORD bits,
                        WORD start,WORD run,WORD *end,WORD *next,WORD *n)
{
    bool ok=enter(PUT,bits) && ffv1_actual_line_put(AREA(row),AREA(top),AREA(old),AREA(q),AREA(bank),AREA(dst),
                                                    w,cell,big,bits,start,run,end,next,n);
    if (ok) atomic_fetch_add(&symbols[PUT][bits],*n);
    return ok;
}
bool vive_ffv1_packet_line_get(RW(row),RO(top),RO(q),RW(bank),RO(src),WORD w,WORD cell,WORD big,WORD bits,
                        WORD start,WORD stop,WORD limit,WORD run,WORD *end,WORD *next,WORD *n,WORD *complete)
{
    bool ok=enter(GET,bits) && ffv1_actual_packet_line_get(AREA(row),AREA(top),AREA(q),AREA(bank),AREA(src),
                                                    w,cell,big,bits,start,stop,limit,run,end,next,n,complete);
    if (ok) atomic_fetch_add(&symbols[GET][bits],*n);
    return ok;
}
bool ffv1_actual_range_predict(RO(q),WORD big,WORD l,WORD lt,WORD t,WORD rt,WORD ll,WORD tt,WORD *p,WORD *ctx,WORD *sign);
bool vive_ffv1_range_predict(RO(q),WORD big,WORD l,WORD lt,WORD t,WORD rt,WORD ll,WORD tt,WORD *p,WORD *ctx,WORD *sign)
{
    return enter(PREDICT,0) && ffv1_actual_range_predict(AREA(q),big,l,lt,t,rt,ll,tt,p,ctx,sign);
}
bool ffv1_actual_range_difference(WORD value,WORD pred,WORD sign,WORD bits,WORD *diff);
bool vive_ffv1_range_difference(WORD value,WORD pred,WORD sign,WORD bits,WORD *diff)
{
    return enter(DIFFERENCE,bits) && ffv1_actual_range_difference(value,pred,sign,bits,diff);
}
bool ffv1_actual_range_restore(WORD diff,WORD pred,WORD sign,WORD bits,WORD *value);
bool vive_ffv1_range_restore(WORD diff,WORD pred,WORD sign,WORD bits,WORD *value)
{
    return enter(RESTORE,bits) && ffv1_actual_range_restore(diff,pred,sign,bits,value);
}
bool ffv1_actual_packet_slice_count(RO(src),WORD ec,WORD limit,WORD *count);
bool vive_ffv1_packet_slice_count(RO(src),WORD ec,WORD limit,WORD *count)
{
    return enter(COUNT,0) && ffv1_actual_packet_slice_count(AREA(src),ec,limit,count);
}
bool ffv1_actual_slice_crc(RO(src),WORD size,WORD ref,WORD *crc);
bool vive_ffv1_slice_crc(RO(src),WORD size,WORD ref,WORD *crc)
{
    return enter(CRC,0) && ffv1_actual_slice_crc(AREA(src),size,ref,crc);
}
bool ffv1_actual_packet_slice(RO(src),WORD index,WORD version,WORD ec,WORD *start,WORD *total);
bool vive_ffv1_packet_slice(RO(src),WORD index,WORD version,WORD ec,WORD *start,WORD *total)
{
    return enter(TAIL,0) && ffv1_actual_packet_slice(AREA(src),index,version,ec,start,total);
}
bool ffv1_actual_slice_seal(RW(dst),WORD payload,WORD index,WORD version,WORD ec,WORD ref,WORD *used);
bool vive_ffv1_slice_seal(RW(dst),WORD payload,WORD index,WORD version,WORD ec,WORD ref,WORD *used)
{
    return enter(SEAL,0) && ffv1_actual_slice_seal(AREA(dst),payload,index,version,ec,ref,used);
}
