/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Compare the checked source to FFmpeg's actual get_vlc2 tables, using a
   zero-padded stock bit buffer and a separately enforced physical/logical end. */
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/get_bits.h"
#include "libavcodec/mpegaudiodata.h"

extern bool vive_mp3_huff_code(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_mp3_huff_pair(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_mp3_huff_quad(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);

static unsigned stock_symbol(GetBitContext *gb, unsigned book)
{
    if (book >= 32) {
        VLC *table = &ff_huff_quad_vlc[book - 32];
        return get_vlc2(gb, table->table, table->bits, 1);
    }
    unsigned group = ff_mpa_huff_data[book][0];
    if (!group) return 0;
    unsigned sym = get_vlc2(gb, ff_huff_vlc[group], 7, 3);
    return ((sym >> 5) << 4) | (sym & 15);
}

static int stock_magnitude(GetBitContext *gb, unsigned value, unsigned linbits)
{
    if (value == 15) value += get_bitsz(gb, linbits);
    return value && get_bits1(gb) ? -(int)value : (int)value;
}

int main(void)
{
    const uint64_t sentinel = UINT64_C(0x9f83d82b1);
    unsigned cases=0, code_ok=0, value_ok=0, code_short=0, value_short=0;
    uint8_t row[12];
    ff_mpegaudiodec_common_init_static();
    while (fread(row,1,sizeof row,stdin)==sizeof row) {
        unsigned book=row[0], start=row[1], limit=row[2], n=row[3];
        uint8_t data[8+AV_INPUT_BUFFER_PADDING_SIZE]={0};
        memcpy(data,row+4,n);
        GetBitContext gb;
        if (init_get_bits8(&gb,data,n)<0) return 2;
        skip_bits_long(&gb,start);
        unsigned symbol=stock_symbol(&gb,book), end=get_bits_count(&gb);
        bool ok=end<=limit && end<=8*n;
        uint64_t pos=sentinel, actual=sentinel, second=sentinel;
        bool got=vive_mp3_huff_code(data,n,start,limit,book,&pos,&actual);
        if (got!=ok || (ok ? (pos!=end || actual!=symbol) : (pos!=sentinel || actual!=sentinel))) goto mismatch;
        if (ok) ++code_ok; else ++code_short;
        pos=actual=sentinel;
        uint64_t a=0,b=0;
        if (book<32) {
            unsigned lin=ff_mpa_huff_data[book][1];
            a=(uint64_t)(int64_t)stock_magnitude(&gb,symbol>>4,lin);
            b=(uint64_t)(int64_t)stock_magnitude(&gb,symbol&15,lin);
            got=vive_mp3_huff_pair(data,n,start,limit,book,&pos,&actual,&second);
        } else {
            for (int k=0; k<4; k++)
                if (symbol & (8>>k)) a |= (uint64_t)(get_bits1(&gb) ? 255 : 1) << (8*k);
            got=vive_mp3_huff_quad(data,n,start,limit,book-32,&pos,&actual);
        }
        end=get_bits_count(&gb); ok=end<=limit && end<=8*n;
        if (got!=ok || (ok ? (pos!=end || actual!=a || (book<32 && second!=b)) :
                               (pos!=sentinel || actual!=sentinel || second!=sentinel))) goto mismatch;
        if (ok) ++value_ok; else ++value_short;
        ++cases;
        continue;
mismatch:
        fprintf(stderr,"mismatch at query %u book=%u start=%u limit=%u physical=%u got=%d expected=%d bit=%llu/%u value=%llu\n",
                cases,book,start,limit,n,got,ok,(unsigned long long)pos,end,(unsigned long long)actual);
        return 1;
    }
    if (ferror(stdin)) return 2;
    uint8_t zero=0;
    uint64_t p=sentinel, a=sentinel, b=sentinel;
    if (vive_mp3_huff_code(&zero,1,0,8,34,&p,&a) ||
        vive_mp3_huff_pair(&zero,1,0,8,32,&p,&a,&b) ||
        vive_mp3_huff_quad(&zero,1,0,8,2,&p,&a) ||
        vive_mp3_huff_code(&zero,1,UINT64_MAX,UINT64_MAX,0,&p,&a) ||
        p!=sentinel || a!=sentinel || b!=sentinel) return 3;
    printf("{\"records\":%u,\"symbols\":%u,\"symbol_refusals\":%u,\"signed_values\":%u,\"value_refusals\":%u}\n",
           cases,code_ok,code_short,value_ok,value_short);
    return cases==0;
}
