/* SPDX-License-Identifier: LGPL-2.1-or-later */
#undef NDEBUG
#include <assert.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/dsd.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/avassert.h"

/* Each reference is compiled directly from the unmodified pinned source.
 * The second name set is the same actual adapter used in a registered build. */
#define ff_init_dsd_data original_init
#define ff_dsd2pcm_translate original_translate
#include "libavcodec/dsd.c"
#undef ff_init_dsd_data
#undef ff_dsd2pcm_translate
#define ff_init_dsd_data checked_init
#define ff_dsd2pcm_translate checked_translate
#include "translate_adapter.h"
#undef ff_init_dsd_data
#undef ff_dsd2pcm_translate

static uint32_t seed = 291561;
static uint32_t draw(void)
{
    seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;
    return seed;
}
int main(void)
{
    static const int modes[]={FE_TONEAREST,FE_TOWARDZERO,FE_DOWNWARD,FE_UPWARD};
    unsigned cases=0,cells=0;
    for(unsigned mode=0;mode<4;mode++){
        assert(fesetround(modes[mode])==0);
        feclearexcept(FE_ALL_EXCEPT);
        dsd_ctables_tableinit();
        int flags=fetestexcept(FE_ALL_EXCEPT);
        feclearexcept(FE_ALL_EXCEPT);
        dsd_make_tables();
        assert(flags==fetestexcept(FE_ALL_EXCEPT));
        for(unsigned i=0;i<6*256;i++){
            uint64_t x,y;
            memcpy(&x,&ctables_lsbf[i/256][i%256],8);memcpy(&y,&ctables_msbf[i/256][i%256],8);
            assert(x==AV_RL64(dsd_lsb_tables+8*i) && y==AV_RL64(dsd_msb_tables+8*i));
            cells+=2;
        }
        for(unsigned j=0;j<4096;j++){
            union { uint8_t b[4096];float f[1024]; } stock,checked;
            DSDContext a,b;
            unsigned count=draw()%37U;
            int is=(int)(draw()%9U)-4,os=(int)(draw()%7U)-3,lsbf=draw()&1;
            int start=512+(draw()%32),dest= j%3==0 ? 128 : j%3==1?134:512;
            for(unsigned i=0;i<sizeof(stock);i++)stock.b[i]=draw();
            memcpy(&checked,&stock,sizeof(stock));
            a.pos=draw()&15;for(unsigned i=0;i<16;i++)a.buf[i]=draw();
            b=a;
            feclearexcept(FE_ALL_EXCEPT);
            original_translate(&a,count,lsbf,stock.b+start,is,stock.f+dest,os);
            flags=fetestexcept(FE_ALL_EXCEPT);
            feclearexcept(FE_ALL_EXCEPT);
            checked_translate(&b,count,lsbf,checked.b+start,is,checked.f+dest,os);
            assert(flags==fetestexcept(FE_ALL_EXCEPT));
            assert(!memcmp(&stock,&checked,sizeof(stock)) && a.pos==b.pos && !memcmp(a.buf,b.buf,16));
            cases++;
        }
    }
    assert(fesetround(FE_TONEAREST)==0);
    printf("%u coefficient table entries, %u overlapping and signed-stride calls with PCM, FIFO and exceptions\n",cells,cases);
    return 0;
}
