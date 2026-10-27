/* Independent MSB-first bit placement, with both views ending at PROT_NONE. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern bool vive_copy_bits(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);

static uint8_t *ending(size_t page)
{
    uint8_t *p = mmap(NULL, page*2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED && !mprotect(p+page, page, PROT_NONE));
    return p+page;
}

static void reference(const uint8_t *src, size_t n, uint8_t *dst, size_t pos)
{
    for (size_t i = 0; i < n*8; i++) {
        unsigned mask = 1u << (7 - ((pos+i) & 7));
        unsigned bit = (src[i/8] >> (7 - (i & 7))) & 1u;
        unsigned at = (pos+i)/8;
        dst[at] = (dst[at] & ~mask) | (bit ? mask : 0);
    }
}

int main(void)
{
    size_t page = sysconf(_SC_PAGESIZE);
    uint8_t *a = ending(page), *b = ending(page), expect[256];
    unsigned accepted = 0, rejected = 0;
    for (unsigned n = 0; n <= 128; n++) {
        uint8_t *src = a-n;
        for (unsigned i = 0; i < n; i++)
            src[i] = i*37 + n*19 + 0xd3;
        for (unsigned start = 0; start < 32; start++) {
            size_t required = (start+n*8+7)/8;
            for (size_t cap = 0; cap <= required+2; cap++) {
                uint8_t *dst = b-cap;
                for (size_t i = 0; i < cap; i++)
                    dst[i] = expect[i] = i*83 + cap*17;
                uint64_t next = UINT64_MAX, ok;
                assert(vive_copy_bits(src,n,dst,cap,start,&next,&ok));
                assert(ok == (cap >= required));
                assert(next == start + (ok ? n*8 : 0));
                if (ok) {
                    reference(src,n,expect,start);
                    accepted++;
                } else {
                    rejected++;
                }
                assert(!memcmp(dst,expect,cap));
            }
        }
    }
    for (uint64_t k = 0; k < 8; k++) {
        uint64_t start = UINT64_MAX-k, next = 0, ok;
        assert(vive_copy_bits(a-1,1,b-8,8,start,&next,&ok) && !ok && next==start);
        rejected++;
    }
    printf("%u accepted and %u refused copy positions; cursors and all destination bits matched\n",
           accepted, rejected);
    munmap(a-page,page*2);
    munmap(b-page,page*2);
}
