#ifdef __linux__
#define _GNU_SOURCE
#endif
/* These calls and canary checks must run even in a release-mode compiler. */
#undef NDEBUG
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#ifndef MAP_ANONYMOUS
#define MAP_ANONYMOUS MAP_ANON
#endif
#endif

bool vive_projected(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_measure(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_shared(uint8_t *,size_t,uint64_t *);
bool vive_captured(uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_custody(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_siblings(uint8_t *,size_t,uint64_t,uint64_t *);
bool vive_empty_siblings(uint8_t *,size_t,uint64_t *);
bool vive_empty_whole(uint8_t *,size_t,uint64_t,uint64_t *);

bool vive_tagged_rows(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                      uint64_t *,uint64_t *,uint64_t *,uint64_t *);

static void check_tagged_rows(uint8_t *end) {
    const uint8_t tags[] = {14, 0, 255, 9, 8, 2, 1, 7};
    const uint64_t cases[][4] = {{8,120,0,40}, {8,117,2,40}, {7,120,0,40},
                                 {8,18,1,40}, {8,12,2,8}, {0,0,UINT64_MAX,0}};
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        size_t n = cases[i][0], bytes = cases[i][1];
        uint64_t row = cases[i][2], cells = cases[i][3], total = 0, last = 97;
        uint8_t *data = end - bytes;
        for (size_t j = 0; j < bytes; ++j) data[j] = (uint8_t)(31*j + 7);
        while (row < 8 && row < n) {
            size_t cell = 5*row + (tags[row]&3);
            if (cell < cells) {
                size_t at = 3*cell;
                if (at+3 > bytes) break;
                last = (uint64_t)data[at]<<16 | (uint64_t)data[at+1]<<8 | data[at+2];
                total += last;
            }
            ++row;
        }
        uint64_t out[4], expected[] = {total, row, last, row < 8};
        assert(vive_tagged_rows(tags, n, data, bytes, cases[i][2], 8, cells,
                                out, out+1, out+2, out+3));
        assert(!memcmp(out, expected, sizeof out));
    }
}

bool vive_nested_prefix(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);

static void check_nested_prefix(uint8_t *end, uint8_t *dst_end) {
    const uint64_t start = UINT64_MAX - 2;
    const uint8_t data[] = {1, 2, 3, 4};
    uint64_t count;
    for (size_t length = 0; length <= sizeof data; ++length) {
        uint8_t *src = end - length;
        uint8_t *dst = dst_end - sizeof data;
        memcpy(src, data, length);
        memset(dst, 0x42, sizeof data);
        count = 99;
        assert(vive_nested_prefix(src, length, dst, sizeof data, 2, start, UINT64_MAX, &count)
               == (length == sizeof data));
        assert(count == (length == sizeof data ? length : 99));
        for (size_t i = 0; i < sizeof data; ++i)
            assert(dst[i] == (i < length ? (uint8_t)(data[i] ^ (start + i % 2)) : 0x42));
    }
}

static size_t acquired, released;
void *window_malloc(size_t bytes) { void *p = malloc(bytes); acquired += p != NULL; return p; }
void window_free(void *p) { released += p != NULL; free(p); }

bool vive_paint_range(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t *, uint64_t *, uint64_t *, uint64_t *);

static void check_byte_visitor(uint8_t *end) {
    uint64_t tag, payload, visits, indices;
    uint8_t *bytes = end - 2;
    bytes[-1] = 0xce;
    memcpy(bytes, (uint8_t[]){0x00, 0x11}, 2);
    assert(vive_paint_range(bytes, 2, 0, 3, 9, 0, &tag, &payload, &visits, &indices));
    assert(tag == 0 && payload == 7 && visits == 2 && indices == 0x12);
    assert(bytes[0] == 9 && bytes[1] == 9);
    memcpy(bytes, (uint8_t[]){0xaa, 0x10}, 2);
    assert(vive_paint_range(bytes, 2, 0, 1, 9, 1, &tag, &payload, &visits, &indices));
    assert(tag == 0 && payload == 19 && visits == 1 && indices == 0x1);
    assert(bytes[0] == 9 && bytes[1] == 0x10);
    assert(vive_paint_range(bytes, 2, 1, 1, 42, 0, &tag, &payload, &visits, &indices));
    assert(tag == 1 && payload == 1 && visits == 1 && indices == 0x2);
    assert(bytes[-1] == 0xce && bytes[0] == 9 && bytes[1] == 42);
}

int main(void) {
#ifdef _WIN32
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    const size_t page = info.dwPageSize;
    uint8_t *mapping = VirtualAlloc(NULL, 4 * page, MEM_RESERVE | MEM_COMMIT, PAGE_NOACCESS);
    assert(mapping);
    DWORD old;
    assert(VirtualProtect(mapping, page, PAGE_READWRITE, &old));
    assert(VirtualProtect(mapping + 2*page, page, PAGE_READWRITE, &old));
#else
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *mapping = mmap(NULL, 4 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(mapping != MAP_FAILED);
    assert(!mprotect(mapping, page, PROT_READ | PROT_WRITE));
    assert(!mprotect(mapping + 2*page, page, PROT_READ | PROT_WRITE));
#endif
    uint8_t *src = mapping + page - 6, *dst = mapping + 3*page - 8;
    check_tagged_rows(mapping + page);
    check_byte_visitor(mapping + page);
    check_nested_prefix(mapping + page, mapping + 3*page);
    memcpy(src, (uint8_t[]){11,22,33,44,55,66}, 6);
    const uint64_t sentinel = UINT64_C(0xdeadbeef);
    uint64_t out;
    for (uint64_t mode = 0; mode < 3; ++mode) {
        memset(dst, 17, 8); out = sentinel;
        assert(vive_projected(src,6,dst,8,2,4,mode,&out) == (mode==0));
        assert(out == (mode ? sentinel : 44+2+6*256+8*65536));
        assert(!memcmp(dst,(uint8_t[]){17,17,17,44,17,17,17,17},8));
    }
    memset(dst, 17, 8); out = sentinel;
    assert(!vive_projected(src,6,dst,8,3,4,0,&out));
    assert(!vive_projected(src,6,dst,8,1,2,0,&out)); /* inner window exceeds its parent */
    assert(out == sentinel && !memcmp(dst,(uint8_t[]){17,17,17,17,17,17,17,17},8));
    assert(vive_measure(src,6,dst,8,6,0,8,0,&out) && out == 0);
    assert(vive_measure(src,6,dst,8,3,3,7,1,&out) && out == 49);
    assert(vive_measure(NULL,0,NULL,0,0,0,0,0,&out) && out == 0);
    assert(vive_measure(mapping+page,0,mapping+3*page,0,0,0,0,0,&out) && out == 0);
    out = sentinel;
    assert(!vive_measure(src,6,dst,8,7,0,8,0,&out) && out == sentinel);
    assert(!vive_measure(src,6,dst,8,UINT64_MAX,2,0,0,&out) && out == sentinel);
    assert(!vive_measure(src,6,dst,8,1,UINT64_MAX,0,0,&out) && out == sentinel);
    /* Reject before narrowing either word to a 32-bit host size_t. */
    const uint64_t past_u32 = UINT64_C(1) << 32;
    assert(!vive_measure(src,6,dst,8,past_u32,0,0,0,&out) && out == sentinel);
    assert(!vive_measure(src,6,dst,8,1,past_u32,0,0,&out) && out == sentinel);
    assert(!vive_measure(NULL,0,NULL,0,1,0,0,0,&out) && out == sentinel);
    dst[0]=4;dst[1]=9;dst[2]=16;
    assert(vive_shared(dst,8,&out) && out == 13 && dst[0] == 13);
    assert(vive_captured(dst,8,7,1,&out) && out == 1 && dst[7] == 88);
    for (unsigned mode=0; mode<3; ++mode) {
        memset(dst,17,8); out=sentinel;
        assert(vive_siblings(dst,mode==0 ? 4 : 8,mode==1,&out) == (mode==2));
        assert(out == (mode==2 ? 12 : sentinel));
        assert(!memcmp(dst,mode==0 ? (uint8_t[]){17,17,17,17,17,17,17,17} :
                    (uint8_t[]){17,17,81,91,17,17,17,17},8));
    }
    assert(vive_empty_siblings(NULL,0,&out) && out==0);
    assert(vive_empty_whole(NULL,0,0,&out) && out==0);
    for (unsigned offset=0; offset<=8; ++offset)
        assert(vive_empty_whole(dst,8,offset,&out) && out==8+16*8);
    out=sentinel;
    assert(!vive_empty_whole(dst,8,9,&out) && out==sentinel);
    assert(!vive_empty_whole(dst,8,UINT64_MAX,&out) && out==sentinel);
    for (unsigned mode=0; mode<4; ++mode) {
        memset(dst, 17, 8);out=sentinel;
        /* Invalid range, admitted ordinary refusal, admitted fault, admitted success. */
        const uint64_t offset=mode ? 1 : UINT64_MAX, flag=mode==3 ? 0 : mode;
        assert(vive_custody(dst,8,offset,1,flag,&out) == (mode==3));
        assert(out == (mode==3 ? 90 : sentinel));
        assert(dst[1] == (mode ? 90 : 17));
        assert(acquired == mode+1 && released == acquired);
    }
#ifdef _WIN32
    assert(VirtualFree(mapping, 0, MEM_RELEASE));
#else
    assert(!munmap(mapping,4*page));
#endif
}
