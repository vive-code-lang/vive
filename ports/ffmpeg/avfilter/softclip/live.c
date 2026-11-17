/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include "../held_audio_test.h"

int main(void)
{
    static const char *const types[] = {"hard","tanh","atan","cubic","exp","alg","quintic","sin","erf"};
    static const int modes[] = { FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO };
    static const uint32_t ieee32[] = {0x80000000,0x3f400000,0x7fc00519,0xbf700000,0xffc000a5,0xff800000,1,0x7f800000};
    static const uint64_t ieee64[] = {0x8000000000000000ULL,0x3fe8000000000000ULL,0x7ff8000000000519ULL,0xbfee000000000000ULL,
                                      0xfff80000000000a5ULL,0xfff0000000000000ULL,1,0x7ff0000000000000ULL};
    static const float ordinary32[] = {-.75f,.57f,.71f,-.003f,0.f,-0.f,1.871f,-1.13f};
    static const double ordinary64[] = {-.75,.57,.71,-.003,0.,-0.,1.871,-1.13};
    for (unsigned m=0;m<4;m++) {
        if (fesetround(modes[m]))return 1;
        for (unsigned c=0;c<9;c++) {
            for (unsigned os=1;os<=3;os+=2) {
                char options[128];
                snprintf(options,sizeof(options),"type=%s:threshold=.691:param=1.27:output=.891:oversample=%u",types[c],os);
                for (unsigned width=4;width<=8;width+=4) {
                    uint32_t row[]={m,c,os,width};
                    const void *data=width==4 ? (os==1?(const void*)ieee32:(const void*)ordinary32)
                                              : (os==1?(const void*)ieee64:(const void*)ordinary64);
                    if (fwrite(row,sizeof(row),1,stdout)!=1 ||
                        held_audio_row("asoftclip",options,width==4?AV_SAMPLE_FMT_FLTP:AV_SAMPLE_FMT_DBLP,44101,data,8,73))
                        return 1;
                }
            }
        }
    }
    return 0;
}
