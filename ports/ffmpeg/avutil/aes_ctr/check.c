/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/aes_ctr.h"
#include "libavutil/cpu.h"

static const uint8_t key[16]={0x2b,0x7e,0x15,0x16,0x28,0xae,0xd2,0xa6,0xab,0xf7,0x15,0x88,0x09,0xcf,0x4f,0x3c};
static const uint8_t iv[16]={0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xf6,0xf7,0xf8,0xf9,0xfa,0xfb,0xfc,0xfd,0xfe,0xff};

static void hex(const char *tag, const uint8_t *b, size_t n)
{
    printf("%s ",tag);
    for (size_t i=0;i<n;i++) printf("%02x",b[i]);
    putchar('\n');
}
static struct AVAESCTR *context(void)
{
    struct AVAESCTR *a=av_aes_ctr_alloc();
    if (!a || av_aes_ctr_init(a,key)<0) abort();
    av_aes_ctr_set_full_iv(a,iv);
    return a;
}

/* SP 800-38A F.5.1. Split a published block at a non-word boundary. */
static void known(void)
{
    uint8_t block[]={0x6b,0xc1,0xbe,0xe2,0x2e,0x40,0x9f,0x96,0xe9,0x3d,0x7e,0x11,0x73,0x93,0x17,0x2a};
    const uint8_t expected[]={0x87,0x4d,0x61,0x91,0xb6,0x20,0xe3,0x26,0x1b,0xef,0x68,0x64,0x99,0x0d,0xb6,0xce};
    struct AVAESCTR *a=context();
    av_aes_ctr_crypt(a,block,block,3);
    av_aes_ctr_crypt(a,block+3,block+3,13);
    if (memcmp(block,expected,16)) abort();
    hex("NIST",block,16); av_aes_ctr_free(a);
}

static void buffers(void)
{
    int shifts[]={-17,-8,-1,0,1,3,7,8,13,16,32};
    int sizes[]={-2,0,1,3,7,8,15,16,17,23,31,32,33,49,64};
    uint8_t storage[192], prefix[16]={0}, after[23];
    for (int start=0;start<16;start++) for (unsigned i=0;i<sizeof(shifts)/sizeof(*shifts);i++)
        for (unsigned j=0;j<sizeof(sizes)/sizeof(*sizes);j++) {
            struct AVAESCTR *a=context();
            for (unsigned p=0;p<sizeof(storage);p++) storage[p]=p*17+p/7;
            av_aes_ctr_crypt(a,prefix,prefix,start);
            av_aes_ctr_crypt(a,storage+48+shifts[i],storage+48,sizes[j]);
            hex("packet",storage+24,116);
            hex("IV",av_aes_ctr_get_iv(a),16);
            memset(after,0,sizeof(after)); av_aes_ctr_crypt(a,after,after,sizeof(after));
            hex("following",after,sizeof(after));
            av_aes_ctr_free(a);
        }
}

static void iv_state(void)
{
    uint8_t bits[16], packet[32];
    for (int initial=0;initial<16;initial++) for (int mode=0;mode<6;mode++) {
        struct AVAESCTR *a=context(); memset(packet,0,sizeof(packet));
        av_aes_ctr_crypt(a,packet,packet,initial);
        const uint8_t *borrow=av_aes_ctr_get_iv(a);
        if (mode==0) av_aes_ctr_set_full_iv(a,borrow);
        if (mode==1) av_aes_ctr_set_iv(a,borrow+4);
        if (mode==2) av_aes_ctr_increment_iv(a);
        if (mode==3) { memset(bits,255,sizeof(bits)); av_aes_ctr_set_full_iv(a,bits); }
        if (mode==4) av_aes_ctr_init(a,borrow);
        if (mode==5) { memset(bits,255,sizeof(bits)); av_aes_ctr_set_full_iv(a,bits); av_aes_ctr_increment_iv(a); }
        hex("reset",borrow,16);
        av_aes_ctr_crypt(a,packet,borrow,16);
        hex("borrowed source",packet,16);
        av_aes_ctr_crypt(a,(uint8_t *)borrow,packet,16);
        hex("borrowed destination",borrow,16);
        av_aes_ctr_free(a);
    }
    struct AVAESCTR *a=context(), *b=context();
    av_aes_ctr_set_random_iv(a);
    const uint8_t *random=av_aes_ctr_get_iv(a);
    for (unsigned i=8;i<16;i++) if (random[i]) abort();
    av_aes_ctr_set_full_iv(b,random);
    memset(packet,0,sizeof(packet)); av_aes_ctr_crypt(a,packet,packet,sizeof(packet));
    memset(bits,0,sizeof(bits)); av_aes_ctr_crypt(b,bits,bits,sizeof(bits));
    if (memcmp(packet,bits,sizeof(bits))) abort();
    puts("random IV reproduced"); av_aes_ctr_free(a); av_aes_ctr_free(b); av_aes_ctr_free(NULL);
}
int main(void)
{
    int flags = av_get_cpu_flags();
    for (int use_native = 0; use_native <= 1; use_native++) {
        av_force_cpu_flags(use_native ? flags : 0);
        known();
        buffers();
        iv_state();
    }
    av_force_cpu_flags(-1);
    return 0;
}
