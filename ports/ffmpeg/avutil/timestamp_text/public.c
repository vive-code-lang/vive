/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/timestamp.h"
#include <errno.h>
#include <fenv.h>
#include <limits.h>
#include <locale.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int main(void)
{
    const char *locales[] = {"C", "fr_FR.UTF-8", "ar_EG.UTF-8", "fa_IR.UTF-8"};
    const int rounding[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const int64_t stamps[] = {AV_NOPTS_VALUE, INT64_MIN+1, -9007199254740993LL, -10000, -7, -1,
                              0, 1, 4, 9, 1234, 9007199254740993LL, INT64_MAX};
    const AVRational bases[] = {{1,1},{0,1},{0,-1},{0,0},{1,0},{-1,0},{1,1000},{1,48000},
                                {1001,30000},{-1,INT_MAX},{INT_MAX,1},{INT_MIN,-1},{INT_MAX,INT_MIN}};
    unsigned count=0;
    for (unsigned l=0; l<sizeof(locales)/sizeof(*locales); l++) {
        if (!setlocale(LC_NUMERIC,locales[l])) continue;
        fprintf(stderr,"%s decimal point %s\n",locales[l],localeconv()->decimal_point);
        for (unsigned m=0; m<sizeof(rounding)/sizeof(*rounding); m++) {
            if (fesetround(rounding[m])) return 1;
            for (unsigned i=0; i<sizeof(stamps)/sizeof(*stamps); i++) {
                for (unsigned j=0; j<sizeof(bases)/sizeof(*bases); j++) {
                    AVRational tb=bases[j];
                    char data[AV_TS_MAX_STRING_SIZE+8];
                    memset(data,0x5a,sizeof(data));
                    errno=EDOM; feclearexcept(FE_ALL_EXCEPT);
                    char *result = (count&1) ? av_ts_make_time_string(data+4,stamps[i],&tb) :
                                              av_ts_make_time_string2(data+4,stamps[i],tb);
                    if (result != data+4) return 2;
                    int state[] = {errno,fetestexcept(FE_ALL_EXCEPT)};
                    fwrite(data,sizeof(data),1,stdout);
                    fwrite(state,sizeof(state),1,stdout);
                    count++;
                }
            }
        }
    }
    fprintf(stderr,"%u timestamp calls\n",count);
    return ferror(stdout);
}
