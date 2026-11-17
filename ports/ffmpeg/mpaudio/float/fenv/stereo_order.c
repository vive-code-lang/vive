/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Build-time probe for FFmpeg 8.1.1. The original numerical bodies and
   band widths are included from the supplied FFmpeg source tree. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { LINES = 576 };
#define LEFT_NAN  UINT32_C(0x7fc12345)
#define RIGHT_NAN UINT32_C(0xffc54321)
void probe_stereo(uint32_t *, int, int, int, int, int);

#ifdef MPA_STEREO_KERNEL
#define MODE_EXT_I_STEREO 1
#define MODE_EXT_MS_STEREO 2
#define USE_FLOATS 1
#define FIXR(x) ((float)(x))
#define MULLx(x,y,s) ((y)*(x))
#define INTFLOAT float
#define SUINTFLOAT float
#define DECLARE_ALIGNED(a,t,n) _Alignas(a) t n
#define SBLIMIT 32
typedef struct {
    int header[4], sample_rate_index, other[3], mode_ext, lsf;
    void (*butterflies_float)(float *restrict, float *restrict, int);
} MPADecodeContext;
extern const uint8_t ff_band_size_long[9][22], ff_band_size_short[9][13];
extern float is_table_lsf[2][2][16];
#include "stereo_kernel.inc"

static void (*volatile stereo)(MPADecodeContext *, GranuleDef *, GranuleDef *) = compute_stereo;

void probe_stereo(uint32_t *out, int rate, int first_short, int long_count, int cutoff, int mode)
{
    MPADecodeContext s = {.sample_rate_index=rate, .mode_ext=mode, .butterflies_float=butterflies_float_c};
    GranuleDef l, r = {.short_start=first_short, .long_end=long_count};
    uint32_t left = LEFT_NAN;
    memset(r.scale_factors, 2, sizeof(r.scale_factors));
    for (int i=0; i<LINES; i++) {
        uint32_t right = i < cutoff ? RIGHT_NAN : 0;
        memcpy(&l.sb_hybrid[i], &left, sizeof(left));
        memcpy(&r.sb_hybrid[i], &right, sizeof(right));
    }
    stereo(&s, &l, &r);
    memcpy(out, l.sb_hybrid, sizeof(l.sb_hybrid));
}
#else
#include "stereo_bands.inc"
float is_table_lsf[2][2][16];

enum { SHORT, CUTOFF, FIRST_CLOSED, CLOSED, CALLBACK, PHASES };
static unsigned seen[PHASES][2];

static void observe(int phase, const uint32_t *left, unsigned width)
{
    for (unsigned i=0; i<width; i++) {
        unsigned group = 0;
        for (unsigned bits = width ^ i; bits >>= 1;) group++;
        seen[phase][left[i] == RIGHT_NAN] |= 1u << group;
    }
}

int main(void)
{
    uint32_t left[LINES];
    probe_stereo(left, 0, 13, 22, LINES, 2);
    observe(CALLBACK, left, LINES);
    for (int rate=0; rate<9; rate++) {
        int high=0;
        for (int cut=0; cut<22; cut++) {
            high += ff_band_size_long[rate][cut];
            probe_stereo(left, rate, 13, 22, high, 3);
            int pos=0;
            for (int b=0; b<=cut; b++) {
                int width=ff_band_size_long[rate][b];
                observe(b==cut ? CUTOFF : b==cut-1 ? FIRST_CLOSED : CLOSED, left+pos, width);
                pos += width;
            }
        }
        for (int mixed=0; mixed<2; mixed++) {
            int first=mixed ? 3 : 0, count=mixed ? (rate<=2 ? 8 : 6) : 0, pos=LINES;
            probe_stereo(left, rate, first, count, LINES, 3);
            for (int b=12; b>=first; b--)
                for (int j=0; j<3; j++) {
                    int width=ff_band_size_short[rate][b];
                    pos -= width;
                    observe(SHORT, left+pos, width);
                }
            for (int b=count-1; b>=0; b--) {
                int width=ff_band_size_long[rate][b];
                pos -= width;
                observe(b==count-1 ? FIRST_CLOSED : CLOSED, left+pos, width);
            }
        }
    }
    uint64_t order=0;
    for (int p=0; p<PHASES; p++) {
        if (seen[p][0] & seen[p][1]) {
            fprintf(stderr, "MPEG stereo selected both NaNs in phase %d, groups %#x\n", p, seen[p][0] & seen[p][1]);
            return 1;
        }
        order |= (uint64_t)seen[p][1] << (8*p);
    }
    printf("%" PRIu64 "\n", order);
    return 0;
}
#endif
