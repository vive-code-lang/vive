/* Test-only native traces; compare the original and the substituted decoder
 * on one host. Each record is (start,end,nC,max,TotalCoeff,16 signed levels). */
#ifndef VIVE_CAVLC_EVENTS_H
#define VIVE_CAVLC_EVENTS_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static void entropy_event(int start, int end, int nc, int maximum, int total,
                          const int32_t levels[16]) {
    static FILE *destination;
    const char *path=getenv("VIVE_CAVLC_EVENTS");
    if (!path) return;
    if (!destination && !(destination=fopen(path,"wb"))) abort();
    int32_t row[21] = {start,end,nc,maximum,total};
    for (int i=0; i<16; ++i) row[5+i]=levels[i];
    if (fwrite(row,sizeof(row),1,destination)!=1) abort();
}
#endif
