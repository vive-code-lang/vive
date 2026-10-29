/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include <xmmintrin.h>

typedef bool rows_fn(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern rows_fn vive_baseline_rows, vive_candidate_rows;

static uint32_t seed = 19337;
static uint32_t next(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static void fill(uint8_t *bytes, size_t len, unsigned mode) {
    static const uint32_t edges[] = {
        0, 0x80000000, 1, 0x007fffff, 0x7f7fffff, 0xff7fffff,
        0x7f800000, 0xff800000, 0x7f800001, 0xff800113, 0x7fc00054, 0xffc00032
    };
    for (size_t i = 0; i < len; i += 4) {
        uint32_t v = next();
        if (mode == 1) v = (v & 0x807fffff) | ((112 + next() % 25) << 23);
        if (mode == 2) v = edges[next() % (sizeof edges / sizeof *edges)];
        memcpy(bytes + i, &v, len-i < 4 ? len-i : 4);
    }
}

static uint8_t *guarded_end(size_t page) {
    uint8_t *area = mmap(NULL, 2*page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (area == MAP_FAILED || mprotect(area + page, page, PROT_NONE)) abort();
    return area + page;
}

static void known(rows_fn *run, size_t extent) {
    uint32_t data[16], state[14] = {0};
    uint64_t done = 0, cursors[3];
    for (size_t i = 0; i < 16; ++i) data[i] = 0x3f800000;
    if (!run((uint8_t *)data, extent, (uint8_t *)data, extent, (uint8_t *)state, sizeof state,
             8, 0, 0, 2, &done) || done != 8) abort();
    for (size_t i = 0; i < 8; ++i)
        if (state[i] != (extent == 64 ? 0x41800000u : 0x41000000u)) abort();
    memcpy(cursors, state+8, sizeof cursors);
    if (cursors[0] != extent || cursors[1] != extent || cursors[2] != (64-extent)/32) abort();
}

#ifdef VV_RAW_CONTROL
static int raw_overlap(void) {
    unsigned control = _mm_getcsr();
    for (unsigned i = 0; i < 1024; ++i) {
        uint32_t baseline[80], candidate[80];
        fill((uint8_t *)baseline, sizeof baseline, i%3);
        memcpy(candidate, baseline, sizeof baseline);
        unsigned offset = i%4;
        uint64_t a = UINT64_MAX, b = UINT64_MAX;
        _mm_setcsr((control & ~63u) | (i & 63u));
        bool x = vive_baseline_rows((uint8_t *)baseline, 160, (uint8_t *)(baseline+32), 128,
                      (uint8_t *)(baseline+offset), 56, 8, 0, i%9, 1+i%5, &a);
        unsigned expected = _mm_getcsr();
        _mm_setcsr((control & ~63u) | (i & 63u));
        bool y = vive_candidate_rows((uint8_t *)candidate, 160, (uint8_t *)(candidate+32), 128,
                      (uint8_t *)(candidate+offset), 56, 8, 0, i%9, 1+i%5, &b);
        if (x != y || a != b || expected != _mm_getcsr() || memcmp(baseline,candidate,sizeof baseline))
            return 1;
    }
    _mm_setcsr(control);
    puts("1024 overlapping raw worker calls matched");
    return 0;
}
#endif

int main(void) {
#ifdef VV_RAW_CONTROL
    return raw_overlap();
#endif
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *xe = guarded_end(page), *ye = guarded_end(page), *se = guarded_end(page);
    unsigned control = _mm_getcsr(), admitted = 0, mismatches = 0;
    known(vive_candidate_rows, 64);
    known(vive_candidate_rows, 32);
    for (unsigned i = 0; i < 30000; ++i) {
        unsigned groups = next()%10, reps = next()%16;
        size_t xn = groups*32 + next()%8, yn = groups*32 + next()%8;
        size_t sn = i%9 ? 56 : next()%57;
        if (i%7 == 0 && xn) xn -= 1 + next()%xn;
        if (i%11 == 0 && yn) yn -= 1 + next()%yn;
        uint8_t *x = xe-xn, *y = ye-yn, *state = se-sn;
        uint64_t a = i%4 ? 4*(next()%2) : next()%9, b = i%3 ? 0 : next()%9;
        if (i%97 == 0) a = UINT64_MAX;
        if (i%103 == 0) b = UINT64_MAX;
        fill(x,xn,i%5 == 0 ? 2 : i%3 != 0);
        fill(y,yn,i%7 == 0 ? 2 : i%4 != 0);
        if (i%13 == 0) { y=x; yn=xn; }
        uint8_t initial[56], expected[56];
        fill(initial,sn,i%6 == 0 ? 2 : i%4 != 0);
        unsigned flags = (control & ~63u) | (i & 63u);
        if (i%113 == 0) flags |= 0x8000;
        memcpy(state, initial, sn);
        uint64_t done = UINT64_MAX;
        _mm_setcsr(flags);
        bool ok = vive_baseline_rows(x,xn,y,yn,state,sn,reps,a,b,groups,&done);
        unsigned expected_flags = _mm_getcsr();
        admitted += ok;
        memcpy(expected,state,sn);
        memcpy(state,initial,sn);
        uint64_t observed = UINT64_MAX;
        _mm_setcsr(flags);
        bool candidate = vive_candidate_rows(x,xn,y,yn,state,sn,reps,a,b,groups,&observed);
        unsigned actual_flags = _mm_getcsr();
        if (candidate != ok || done != observed || actual_flags != expected_flags || memcmp(expected,state,sn)) {
            if (mismatches++ < 3)
                fprintf(stderr, "case %u: status %d/%d, flags %x/%x, groups %u, starts %llu/%llu\n",
                        i,ok,candidate,expected_flags,actual_flags,groups,
                        (unsigned long long)a,(unsigned long long)b);
        }
    }
    _mm_setcsr(control);
    munmap(xe-page, 2*page);
    munmap(ye-page, 2*page);
    munmap(se-page, 2*page);
    printf("30000 protected entries, %u admitted, %u mismatches\n", admitted, mismatches);
    return mismatches != 0;
}
