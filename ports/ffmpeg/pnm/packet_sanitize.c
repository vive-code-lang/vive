/* Replay checked packet calls with exact-sized redzones on the input and output. */
#include "codec.h"
#include <assert.h>
#include <inttypes.h>
#include <sanitizer/asan_interface.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t decode_word(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 7; i >= 0; --i) v = (v << 8) | p[i];
    return v;
}

static uint64_t read_word(FILE *f) {
    uint8_t p[8];
    assert(fread(p, sizeof(p), 1, f) == 1);
    return decode_word(p);
}

static uint8_t *buffer(size_t n) {
    uint8_t *p = malloc(n ? n : 1);
    assert(p);
    if (!n) __asan_poison_memory_region(p, 1);
    return p;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    FILE *f = fopen(argv[1], "rb");
    assert(f);
    const uint64_t sentinel = UINT64_C(0xf00d6e7abac00001);
    unsigned calls[5][2] = {{0}};
    int op;
    while ((op = fgetc(f)) != EOF) {
        int valid = fgetc(f);
        assert(op >= 0 && op <= 4 && (valid == 0 || valid == 1));
        uint64_t eof = read_word(f);
        size_t n = read_word(f), capacity = read_word(f), ref_len = read_word(f);
        uint8_t *src = buffer(n), *dst = buffer(capacity), *ref = buffer(ref_len);
        if (n) assert(fread(src, n, 1, f) == 1);
        if (capacity) memset(dst, 0xa5, capacity);
        if (ref_len) assert(fread(ref, ref_len, 1, f) == 1);
        if (op == 0) {
            uint64_t v[8];
            for (size_t i = 0; i < 8; ++i) v[i] = sentinel+i;
            assert(vive_pnm_packet(src, n, eof, v, v+1, v+2, v+3, v+4, v+5, v+6, v+7) == valid);
            assert(ref_len == (valid ? sizeof(v) : 0));
            for (size_t i = 0; i < 8; ++i)
                assert(v[i] == (valid ? decode_word(ref+8*i) : sentinel+i));
        } else if (op == 2) {
            uint64_t skip = sentinel;
            assert(vive_pnm_packet_tail(src, n, eof, capacity, &skip) == valid);
            assert(ref_len == (valid ? 8 : 0));
            assert(skip == (valid ? decode_word(ref) : sentinel));
        } else if (op == 3) {
            uint64_t state = sentinel, skip = sentinel+1;
            assert(vive_pnm_packet_recover(src, n, eof, capacity, &state, &skip) == valid);
            assert(ref_len == (valid ? 16 : 0));
            assert(state == (valid ? decode_word(ref) : sentinel));
            assert(skip == (valid ? decode_word(ref+8) : sentinel+1));
        } else if (op == 4) {
            uint64_t a[6], old = sentinel, current = sentinel+1;
            assert(n == sizeof(a));
            for (size_t i = 0; i < 6; ++i) a[i] = decode_word(src+8*i);
            assert(vive_pnm_packet_cadence(a[0],a[1],a[2],a[3],a[4],a[5],&old,&current) == valid);
            assert(ref_len == (valid ? 16 : 0));
            assert(old == (valid ? decode_word(ref) : sentinel));
            assert(current == (valid ? decode_word(ref+8) : sentinel+1));
        } else {
            uint64_t len = sentinel, consumed = sentinel+1;
            assert(vive_pnm_packet_decode(src, n, dst, capacity, eof, &len, &consumed) == valid);
            assert(valid ? ref_len >= 8 : ref_len == 0);
            assert(len == (valid ? ref_len-8 : sentinel));
            assert(consumed == (valid ? decode_word(ref) : sentinel+1));
            if (valid) {
                assert(len <= capacity && !memcmp(dst, ref+8, len));
                for (size_t i = len; i < capacity; ++i) assert(dst[i] == 0xa5);
            }
        }
        ++calls[op][valid];
        free(src);
        free(dst);
        free(ref);
    }
    assert(!ferror(f));
    fclose(f);
    printf("probe refused %u accepted %u; decode refused %u accepted %u; tail refused %u accepted %u; recover refused %u accepted %u; cadence refused %u accepted %u\n",
           calls[0][0],calls[0][1],calls[1][0],calls[1][1],calls[2][0],calls[2][1],calls[3][0],calls[3][1],calls[4][0],calls[4][1]);
}
