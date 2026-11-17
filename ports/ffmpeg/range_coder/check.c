/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/rangecoder.h"

#define API(P) \
void P##_start_e(RangeCoder *,uint8_t *,int); \
void P##_start_d(RangeCoder *,const uint8_t *,int); \
void P##_states(RangeCoder *,int,int); \
int P##_finish(RangeCoder *,int); \
void P##_put(RangeCoder *,uint8_t *,int); \
int P##_get(RangeCoder *,uint8_t *); \
void P##_refill(RangeCoder *); \
void P##_renorm(RangeCoder *); \
int P##_count(RangeCoder *)
API(stock);
API(vive);

static uint32_t seed = 0x73416a27;
static unsigned random_word(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static void require(int ok, const char *stage, unsigned a, unsigned b)
{
    if (!ok) {
        fprintf(stderr,"%s failed at %u/%u\n",stage,a,b);
        exit(1);
    }
}

static int same(const RangeCoder *a,const uint8_t *abase,const RangeCoder *b,const uint8_t *bbase)
{
    return a->low == b->low && a->range == b->range &&
           a->outstanding_count == b->outstanding_count && a->outstanding_byte == b->outstanding_byte &&
           a->bytestream_start-abase == b->bytestream_start-bbase &&
           a->bytestream-abase == b->bytestream-bbase && a->bytestream_end-abase == b->bytestream_end-bbase &&
           a->overread == b->overread;
}

static void starts(void)
{
    uint8_t data[8];
    for (unsigned first=0; first<65536; first++) {
        const int length=first%7;
        data[0]=first>>8; data[1]=first;
        RangeCoder a,b; memset(&a,0xc5,sizeof(a)); b=a;
        stock_start_d(&a,data,length); vive_start_d(&b,data,length);
        require(!memcmp(&a,&b,sizeof(a)),"decoder prefix",first,length);
        stock_start_e(&a,data,length); vive_start_e(&b,data,length);
        require(!memcmp(&a,&b,sizeof(a)),"encoder prefix",first,length);
    }
}

static void probabilities(void)
{
    for (unsigned i=0; i<2048; i++) {
        RangeCoder a,b; memset(&a,0xd7,sizeof(a)); b=a;
        const int factor=i%3 ? (random_word() & INT32_MAX) : (i%2 ? 0 : 214748364);
        const int cap=1+(random_word()%255);
        stock_states(&a,factor,cap); vive_states(&b,factor,cap);
        require(!memcmp(&a,&b,sizeof(a)),"transition tables",factor,cap);
    }
}

static unsigned carries(void)
{
    const int low[]={0,0xfdff,0xfeff,0xff00,0xff01,0xfffe,0xffff,0x10000,0x10100,0x1feff};
    const int hold[]={-1,0,1,127,254,255,256,510};
    const unsigned pending[]={0,1,2,7,19};
    unsigned count=0;
    for (unsigned i=0;i<sizeof(low)/sizeof(*low);i++)
        for (unsigned j=0;j<sizeof(hold)/sizeof(*hold);j++)
            for (unsigned k=0;k<sizeof(pending)/sizeof(*pending);k++) {
                uint8_t x[40],y[40]; RangeCoder a={0},b={0}; memset(x,0xec,sizeof(x)); memcpy(y,x,sizeof(y));
                stock_start_e(&a,x+2,32); vive_start_e(&b,y+2,32);
                a.low=b.low=low[i]; a.range=b.range=1+(random_word() & 127);
                a.outstanding_count=b.outstanding_count=pending[k]; a.outstanding_byte=b.outstanding_byte=hold[j];
                stock_renorm(&a); vive_renorm(&b);
                require(same(&a,x,&b,y)&&!memcmp(x,y,sizeof(x))&&stock_count(&a)==vive_count(&b),"delayed carry",i,8*j+k);
                count++;
            }
    return count;
}

static uint64_t histories(void)
{
    enum { CAP=4096, MODELS=23 };
    uint8_t raw[2][CAP+32], model[2][MODELS], bits[2048], order[2048]; uint64_t total=0;
    for (unsigned trial=0;trial<512;trial++) {
        RangeCoder a={0},b={0}; int len=trial<8?(int)trial:(int)(random_word()%2048);
        memset(raw,0x93,sizeof(raw)); memset(model,128,sizeof(model)); a.overread=b.overread=73;
        stock_start_e(&a,raw[0]+3,CAP);vive_start_e(&b,raw[1]+3,CAP);
        stock_states(&a,214748364,248);vive_states(&b,214748364,248);
        require(same(&a,raw[0],&b,raw[1]),"encoder span",trial,len);
        for (int k=0;k<len;k++) {
            unsigned m=order[k]=random_word()%MODELS;
            unsigned bit=bits[k]=trial%5==0 ? trial&1 : random_word()&1;
            size_t at=a.bytestream-raw[0];
            stock_put(&a,&model[0][m],bit);vive_put(&b,&model[1][m],bit);
            require(same(&a,raw[0],&b,raw[1])&&model[0][m]==model[1][m]&&stock_count(&a)==vive_count(&b)&&
                    !memcmp(raw[0]+at,raw[1]+at,(size_t)(a.bytestream-raw[0])-at+1),"encode",trial,k);
        }
        int bytes=stock_finish(&a,trial%3);int bytes1=vive_finish(&b,trial%3);
        require(bytes==bytes1&&same(&a,raw[0],&b,raw[1])&&!memcmp(raw[0],raw[1],sizeof(raw[0])),"terminate",trial,len);
        stock_start_d(&a,raw[0]+3,bytes);vive_start_d(&b,raw[1]+3,bytes);
        memset(model,128,sizeof(model));
        for (int k=0;k<len;k++) {
            unsigned m=order[k],x=stock_get(&a,&model[0][m]),y=vive_get(&b,&model[1][m]);
            require(x==y&&x==bits[k]&&model[0][m]==model[1][m]&&same(&a,raw[0],&b,raw[1]),"decode",trial,k);
        }
        total+=len;
    }
    return total;
}

static uint64_t short_inputs(void)
{
    uint8_t data[131],m0,m1; uint64_t virtual_reads=0;
    for (unsigned trial=0;trial<1024;trial++) {
        RangeCoder a={0},b={0}; const unsigned len=trial%65;
        for(unsigned i=0;i<sizeof(data);i++)data[i]=random_word();
        if(trial%5==0)data[0]=data[1]=255;
        stock_start_d(&a,data,len);vive_start_d(&b,data,len);
        stock_states(&a,214748364,248);vive_states(&b,214748364,248);m0=m1=128;
        for(unsigned i=0;i<512;i++) {
            int x=stock_get(&a,&m0),y=vive_get(&b,&m1);
            require(x==y&&m0==m1&&same(&a,data,&b,data),"short decode",trial,i);
        }
        a.range=b.range=63;a.low=b.low=89;stock_refill(&a);vive_refill(&b);
        require(same(&a,data,&b,data),"explicit refill",trial,len);virtual_reads+=a.overread;
    }
    require(virtual_reads>0,"virtual read",0,0);return virtual_reads;
}

int main(void)
{
    starts();probabilities();unsigned delayed=carries();uint64_t bits=histories(),virtual_reads=short_inputs();
    printf("65,536 prefixes, 2,048 probability tables, %u carry states, %llu encoded/decoded bits, %llu virtual reads matched\n",
           delayed,(unsigned long long)bits,(unsigned long long)virtual_reads);return 0;
}
