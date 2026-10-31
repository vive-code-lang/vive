/* Host refusal must precede execution/publication; Source Err remains a value. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern bool vive_source(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);

static void reset(uint64_t *out) {
    for (unsigned i=0;i<4;i++) out[i]=UINT64_MAX-i;
}
static bool untouched(const uint64_t *out) {
    for (unsigned i=0;i<4;i++) if (out[i]!=UINT64_MAX-i) return false;
    return true;
}

int main(void) {
    const uint8_t data[2]={10,3};
    uint64_t out[4];reset(out);
    if (!vive_source(data,2,&out[0],&out[1],&out[2],&out[3]) ||
        out[0]!=1 || out[1]!=5 || out[2]!=3 || out[3]!=1) return 1;
    reset(out);
    if (!vive_source(NULL,0,&out[0],&out[1],&out[2],&out[3]) ||
        out[0] || out[1] || out[2] || out[3]) return 2;
    reset(out);
    if (vive_source(data,2,&out[0],&out[0],&out[2],&out[3]) || !untouched(out)) return 3;
    reset(out);
    uint64_t storage[2]={0,0};uint8_t *view=(uint8_t *)storage;
    view[0]=10;view[1]=3;
    uint8_t before[sizeof storage];memcpy(before,storage,sizeof before);
    if (vive_source(view,2,&storage[0],&out[1],&out[2],&out[3]) ||
        memcmp(before,storage,sizeof before) || !untouched(out)) return 4;
    reset(out);
    if (vive_source(data,2,&out[0],NULL,&out[2],&out[3]) || !untouched(out)) return 5;
    reset(out);
    if (vive_source((const uint8_t *)(UINTPTR_MAX-1),4,&out[0],&out[1],&out[2],&out[3]) ||
        !untouched(out)) return 6;
    reset(out);
    if (vive_source(NULL,2,&out[0],&out[1],&out[2],&out[3]) || !untouched(out)) return 7;
    puts("7");
    return 0;
}
