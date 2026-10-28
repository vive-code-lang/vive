/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <stdio.h>
#include "vive_rawenc.h"

struct Transfer { unsigned calls; uint64_t offset, length; bool accept; };

bool vive_rawenc_avio_write(uint64_t handle, uint64_t offset, uint64_t length)
{
    struct Transfer *t = (void *)(uintptr_t)handle;
    t->calls++;
    t->offset = offset;
    t->length = length;
    return t->accept;
}

int main(void)
{
    const uint8_t bytes[8] = {0};
    const uint64_t cases[][2] = {{0,8},{2,4},{8,0},{9,0},{7,2},{UINT64_MAX,2},{2,UINT64_MAX}};
    for (unsigned i=0; i<sizeof(cases)/sizeof(cases[0]); i++) {
        uint64_t offset=cases[i][0], n=cases[i][1], written=UINT64_MAX;
        struct Transfer t={.accept=true};
        bool result=vive_rawenc_write_range(bytes,sizeof(bytes),(uintptr_t)&t,offset,n,&written);
        if (i<3) assert(result && written==n && t.calls==1 && t.offset==offset && t.length==n);
        else assert(!result && written==UINT64_MAX && t.calls==0);
    }
    struct Transfer t={0};
    uint64_t written=UINT64_MAX;
    assert(!vive_rawenc_write_range(bytes,sizeof(bytes),(uintptr_t)&t,2,4,&written));
    assert(t.calls==1 && t.offset==2 && t.length==4 && written==UINT64_MAX);
    puts("3 valid borrowed ranges; 4 out-of-bounds refusals before I/O; 1 synchronous leaf refusal");
    return 0;
}
