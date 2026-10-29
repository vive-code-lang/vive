#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

extern bool vive_record_sort(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_record_case(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t *);

static uint8_t data[8192];
static size_t len;
static uint64_t base, count, width, stop, policy, calls;

static uint32_t key(const uint8_t *p) {
    size_t bytes = width < 4 ? width : 4;
    size_t field = width >= 8 ? 4 : 0;
    uint32_t value = 0;
    for (size_t i=0; i<bytes; ++i) value |= (uint32_t)p[field+i] << (8*i);
    return value;
}

bool vive_record_compare(const uint8_t *a, size_t an, const uint8_t *b, size_t bn, uint64_t *order) {
    assert(an == width && bn == width && width && base <= len && count <= (len-base)/width);
    uintptr_t first=(uintptr_t)(data+base), x=(uintptr_t)a-first, y=(uintptr_t)b-first;
    assert(x/width < count && y/width < count && x%width==0 && y%width==0 && x!=y);
    if (calls++ == stop) {
        if (policy == 1) return false;
        *order = 3;
        return true;
    }
    uint32_t left=key(a), right=key(b);
    *order = left < right ? 0 : left > right ? 2 : 1;
    return true;
}

static int nibble(char c) { return c <= '9' ? c-'0' : c-'a'+10; }

int main(void) {
    uint64_t op,i,j,field;
    char hex[2*sizeof(data)+1];
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64
                 " %"SCNu64" %"SCNu64" %"SCNu64" %zu", &op,&base,&count,&width,&i,&j,&field,&stop,&policy,&len)==10) {
        assert(len <= sizeof(data));
        if(len) {
            assert(scanf("%16384s",hex)==1);
            for(size_t k=0;k<len;++k) data[k]=(uint8_t)(16*nibble(hex[2*k])+nibble(hex[2*k+1]));
        }
        calls=0;
        uint64_t value=UINT64_MAX;
        bool ok=op ? vive_record_sort(data,len,base,count,width,&value)
                   : vive_record_case(data,len,base,count,width,i,j,field,&value);
        printf("%u %"PRIu64" %"PRIu64" ",(unsigned)ok,value,calls);
        for(size_t k=0;k<len;++k) printf("%02x",data[k]);
        putchar('\n');
    }
}
