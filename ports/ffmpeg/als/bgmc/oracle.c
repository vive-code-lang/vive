/* Differential execution against a separate, pristine libavcodec/bgmc.o.
 * SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/bgmc.h"
#include "libavutil/mem.h"
#include "bgmc_exports.h"

int oracle_init(void *, uint8_t **, int **);
void oracle_close(uint8_t **, int **);
int oracle_start(GetBitContext *, unsigned *, unsigned *, unsigned *);
void oracle_end(GetBitContext *);
void oracle_decode(GetBitContext *, unsigned, int32_t *, int, unsigned, unsigned *, unsigned *, unsigned *,
                   uint8_t *, int *);

static int ordinal, fail_at, allocations, frees;
static void *first, *second;

void *bgmc_test_malloc(size_t size)
{
    ordinal++;
    if (ordinal == fail_at)
        return NULL;
    void *p = av_malloc(size);
    if (ordinal == 1) first = p;
    else second = p;
    allocations += p != NULL;
    return p;
}

void bgmc_test_freep(void *slot)
{
    void *p;
    memcpy(&p, slot, sizeof(p));
    if (p) {
        if (p != first && p != second) abort();
        frees++;
    }
    av_freep(slot);
}

static void require(int ok, const char *what, unsigned seed, int step)
{
    if (!ok) {
        fprintf(stderr, "%s seed=%u step=%d\n", what, seed, step);
        exit(1);
    }
}

static uint32_t draw(uint32_t *state)
{
    uint32_t x = *state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    return *state = x;
}

static void allocation_trials(void)
{
    for (int arm = 0; arm < 2; arm++) {
        for (int fault = 0; fault <= 2; fault++) {
            ordinal = allocations = frees = 0; first=second=NULL; fail_at = fault;
            uint8_t *lut = NULL;
            int *tags = NULL;
            int rc = arm ? ff_bgmc_init(NULL, &lut, &tags) : oracle_init(NULL, &lut, &tags);
            require(ordinal == 2 && rc == (fault ? AVERROR(ENOMEM) : 0), "allocation result", arm, fault);
            if (fault)
                require(!lut && !tags && frees == allocations, "partial allocation cleanup", arm, fault);
            else
                for (int i = 0; i < 4; i++)
                    require(tags[i] == -1, "invalid initial cache tag", arm, i);
            if (arm) ff_bgmc_end(&lut, &tags);
            else oracle_close(&lut, &tags);
            require(!lut && !tags && frees == allocations, "close", arm, fault);
        }
    }
}

static void init_trials(void)
{
    uint8_t data[80] = { 0x73, 0x52, 0x5a, 0x1f, 0xfa, 0xec, 0x66 };
    for (int lim = 0; lim < 56; lim++) {
        for (int start = 0; start <= lim+8; start++) {
            GetBitContext original, surface;
            if (init_get_bits(&original, data, lim) < 0) abort();
            original.index = start; surface = original;
            unsigned h=17,l=19,v=21,hs=h,ls=l,vs=v;
            int a = oracle_start(&original,&h,&l,&v), b = ff_bgmc_decode_init(&surface,&hs,&ls,&vs);
            require(a==b && h==hs && l==ls && v==vs && original.index==surface.index, "start/refusal", lim, start);
            oracle_end(&original); ff_bgmc_decode_end(&surface);
            require(original.index==surface.index, "rewind/clamp", lim, start);
        }
    }
}

int main(void)
{
    allocation_trials(); init_trials();
    unsigned runs=0, symbols=0, padded=0;
    for (unsigned seed=1; seed<=96; seed++) {
        uint8_t data[4096+AV_INPUT_BUFFER_PADDING_SIZE];
        uint32_t random=seed*1103515245u;
        for (unsigned i=0; i<sizeof(data); i++) {
            unsigned x=draw(&random);
            switch (seed%5) {
            case 0: data[i]=0; break;
            case 1: data[i]=255; break;
            case 2: data[i]=(i&1)?0x55:0xaa; break;
            case 3: data[i]=(i%29)?0:x; break;
            default: data[i]=x; break;
            }
        }
        int offset = seed & 7, limit = seed%3 ? (int)(sizeof(data)-AV_INPUT_BUFFER_PADDING_SIZE)*8-7
                                            : 18+offset+(seed%17);
        GetBitContext a,b;
        if (init_get_bits(&a,data,limit)<0) abort();
        a.index=offset; b=a;
        unsigned ha=0,la=0,va=0,hb=0,lb=0,vb=0;
        require(!oracle_start(&a,&ha,&la,&va) && !ff_bgmc_decode_init(&b,&hb,&lb,&vb), "start",seed,0);
        uint8_t lut_a[4096],lut_b[4096],lut_other[4096],tags_other[16];
        int tag_a[4]={-1,-1,-1,-1},tag_b[4]={-1,-1,-1,-1};
        memset(lut_a,0xa5,sizeof(lut_a)); memcpy(lut_b,lut_a,sizeof(lut_a)); memcpy(lut_other,lut_a,sizeof(lut_a));
        memset(tags_other,0xff,sizeof(tags_other));
        int other_big=!HAVE_BIGENDIAN;
        for (int step=0;step<96;step++) {
            int32_t da[142],db[142]; uint8_t other[sizeof(da)];
            memset(da,0xa5,sizeof(da)); memset(db,0xa5,sizeof(db)); memset(other,0xa5,sizeof(other));
            int sx=(step/6+seed)%16, delta=step%6;
            int counts[]={0,1,2,3,5,7,13,29,67,139};
            int count=counts[(step+seed)%10];
            uint64_t pos,h,l,v;
            int good = vive_als_bgmc_decode(data,sizeof(data),other,sizeof(other),lut_other,sizeof(lut_other),
                                            tags_other,sizeof(tags_other),a.index,limit,count,delta,sx,
                                            ha,la,va,other_big,&pos,&h,&l,&v);
            oracle_decode(&a,count,da,delta,sx,&ha,&la,&va,lut_a,tag_a);
            ff_bgmc_decode(&b,count,db,delta,sx,&hb,&lb,&vb,lut_b,tag_b);
            require(good && a.index==b.index && pos==(unsigned)a.index && h==ha && l==la && v==va,
                    "cross-endian state",seed,step);
            require(ha==hb && la==lb && va==vb && !memcmp(da,db,sizeof(da)), "symbols/state",seed,step);
            require(!memcmp(lut_a,lut_b,sizeof(lut_a)) && !memcmp(lut_a,lut_other,sizeof(lut_a))
                    && !memcmp(tag_a,tag_b,sizeof(tag_a)), "cache bank",seed,step);
            for (int i=0;i<count;i++) {
                uint32_t val = other_big ? AV_RB32(other+4*i) : AV_RL32(other+4*i);
                require(val==(uint32_t)da[i], "opposite-endian destination",seed,step);
            }
            for (int i=0;i<4;i++) {
                int val = other_big ? AV_RB32(tags_other+4*i) : AV_RL32(tags_other+4*i);
                require(val==tag_a[i], "opposite-endian cache tag",seed,step);
            }
            runs++; symbols+=count; padded+=a.index==limit+8;
        }
        oracle_end(&a); ff_bgmc_decode_end(&b);
        require(a.index==b.index, "following raw residual position",seed,96);
    }
    printf("{\"subblocks\":%u,\"symbols\":%u,\"clamped_subblocks\":%u,\"allocator_cases\":6}\n",runs,symbols,padded);
    return 0;
}
