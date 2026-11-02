#include "raw_host.h"
#include <string.h>
static RawJob *job(uint64_t h){return (RawJob *)(uintptr_t)h;}
bool vrv_new_packet(uint64_t h,uint64_t n,uint64_t *pos,uint64_t *why){
    RawJob *j=job(h);if(n>j->cap){*why=12;return false;} *pos=j->pos;return true;
}
bool vrv_get_packet(uint64_t h,uint64_t n,uint64_t *pos,uint64_t *why){
    RawJob *j=job(h); if(!vrv_new_packet(h,n,pos,why))return false;
    if(j->cursor==j->n){*why=541478725;return false;}
    uint64_t size=n<j->n-j->cursor?n:j->n-j->cursor;
    memcpy(j->dst,j->src+j->cursor,size);j->cursor+=size;return true;
}
bool vrv_read_row(uint64_t h,uint64_t at,uint64_t n,uint64_t *got,uint64_t *why){
    RawJob *j=job(h);++j->rows;
    if(j->cursor==j->n){*why=541478725;return false;}
    *got=n<j->n-j->cursor?n:j->n-j->cursor;memcpy(j->dst+at,j->src+j->cursor,*got);j->cursor+=*got;return true;
}
bool vrv_skip(uint64_t h,uint64_t n){RawJob *j=job(h);j->skips++;j->cursor+=n<j->n-j->cursor?n:j->n-j->cursor;return true;}
bool vrv_zero(uint64_t h,uint64_t at,uint64_t n){memset(job(h)->dst+at,0,n);return true;}
