#undef NDEBUG
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef bool map(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *);
extern map vive_alternate, vive_wider, vive_narrow;
bool vive_observed(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
bool vive_nested(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);

static unsigned acquired, released;
void *count_malloc(size_t size) { void *p = malloc(size); acquired += p != NULL; return p; }
void count_free(void *p) { released += p != NULL; free(p); }

int main(void) {
    uint8_t *src = malloc(16), *dst = malloc(16);
    assert(src && dst);
    uint64_t result = 37;
    memset(dst,231,16);
    memcpy(src+1,(uint8_t[]){0,1,2,3,4},5);
    assert(vive_alternate(src+1,5,dst+1,6,&result) && result == 5);
    assert(!memcmp(dst+1,(uint8_t[]){5,2,3,0,1,231},6));
    memset(dst,231,16);
    memcpy(src+1,(uint8_t[]){7,32,123},3);
    assert(vive_wider(src+1,3,dst+1,7,&result) && result == 6);
    assert(!memcmp(dst,(uint8_t[]){231,0,123,0,32,0,7,231,231},9));
    memset(dst,231,16); result = 37;
    assert(!vive_wider(src+1,3,dst+1,5,&result) && result == 37);
    assert(!memcmp(dst,(uint8_t[]){231,231,231,231,231,231},6));
    assert(vive_wider(NULL,0,NULL,0,&result) && result == 0);
    result = 37;
    assert(!vive_wider(src+1,3,src+2,6,&result) && result == 37);
    assert(!memcmp(src+1,(uint8_t[]){7,32,123},3));
    memcpy(src+1,(uint8_t[]){0,0,4,0,0,7,0,1,0,0,0,19},12);
    assert(!vive_narrow(src+1,12,dst+1,4,&result) && result == 37);
    assert(!memcmp(dst,(uint8_t[]){231,19,231,231,231,231},6));
    memset(dst,231,16);
    assert(!vive_narrow(src+1,4,dst+1,4,&result) && result == 37 && dst[1] == 231);
    memcpy(src+1,(uint8_t[]){17,13,2,7},4);
    assert(vive_observed(src+1,4,dst+1,4,3,&result) && result == 99);
    assert(!memcmp(dst,(uint8_t[]){231,4,1,231,231,231},6));
    assert(acquired == 0 && released == 0);
    memcpy(src+1,(uint8_t[]){13,17,2,7},4);
    memset(dst,231,16); result=37;
    assert(!vive_observed(src+1,4,dst+1,4,3,&result) && result == 37);
    assert(!memcmp(dst,(uint8_t[]){231,4,1,231,231,231},6));
    assert(acquired == 1 && released == 1);
    memcpy(src+1,(uint8_t[]){9,1,2,3,4,5,99},7);
    memset(dst,231,16);
    assert(vive_nested(src+1,7,dst+1,8,3,&result) && result == 3);
    assert(!memcmp(dst+1,(uint8_t[]){231,231,231,231,4,3,2,231},8));
    memset(dst,231,16); result=37;
    assert(!vive_nested(src+1,7,dst+1,8,4,&result) && result == 37);
    assert(!memcmp(dst+1,(uint8_t[]){231,231,231,231,231,231,231,231},8));
    assert(vive_nested(src+1,7,dst+1,8,0,&result) && result == 0);
    free(dst); free(src);
}
