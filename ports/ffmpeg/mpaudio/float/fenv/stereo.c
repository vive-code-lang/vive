/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <string.h>

unsigned mpa_stereo_dispatch(void);
uint64_t mpa_stereo_profile(unsigned cpu);
void mpa_stereo_lsf(uint32_t *table);
void mpa_stereo_reference(uint32_t *left, uint32_t *right, const uint8_t *sf,
                          unsigned rate, unsigned block, unsigned mixed, unsigned lsf,
                          unsigned compress, unsigned mode, unsigned cpu);
void mpa_aa_reference(uint32_t *samples, unsigned block, unsigned mixed);

#ifdef MPA_STEREO_REFERENCE
#include "mpegaudiodec_float.c"
#include "libavutil/cpu.h"
#include "vive_mp3_stereo_order.h"

static void (*callbacks[2])(float *restrict, float *restrict, int);

unsigned mpa_stereo_dispatch(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < 2; i++) {
        av_force_cpu_flags(i ? -1 : 0);
        AVFloatDSPContext *dsp = avpriv_float_dsp_alloc(0);
        callbacks[i] = dsp->butterflies_float;
        av_free(dsp);
    }
    return callbacks[0] != callbacks[1];
}

uint64_t mpa_stereo_profile(unsigned cpu)
{
    return mp3_stereo_order(callbacks[cpu]);
}

void mpa_stereo_lsf(uint32_t *table)
{
    decode_init_static();
    memcpy(table, is_table_lsf, sizeof(is_table_lsf));
}

void mpa_stereo_reference(uint32_t *left, uint32_t *right, const uint8_t *sf,
                          unsigned rate, unsigned block, unsigned mixed, unsigned lsf,
                          unsigned compress, unsigned mode, unsigned cpu)
{
    MPADecodeContext s = { .sample_rate_index = rate, .mode_ext = mode, .lsf = lsf,
                           .butterflies_float = callbacks[cpu] };
    GranuleDef l = { 0 }, r = { .block_type=block, .switch_point=mixed, .scalefac_compress=compress };
    memcpy(l.sb_hybrid, left, sizeof(l.sb_hybrid));
    memcpy(r.sb_hybrid, right, sizeof(r.sb_hybrid));
    memcpy(r.scale_factors, sf, sizeof(r.scale_factors));
    compute_band_indexes(&s, &r);
    compute_stereo(&s, &l, &r);
    memcpy(left, l.sb_hybrid, sizeof(l.sb_hybrid));
    memcpy(right, r.sb_hybrid, sizeof(r.sb_hybrid));
}

void mpa_aa_reference(uint32_t *samples, unsigned block, unsigned mixed)
{
    MPADecodeContext s = { 0 };
    GranuleDef g = { .block_type=block, .switch_point=mixed };
    memcpy(g.sb_hybrid, samples, sizeof(g.sb_hybrid));
    compute_antialias(&s, &g);
    memcpy(samples, g.sb_hybrid, sizeof(g.sb_hybrid));
}
#else
#include <stdbool.h>
#include <stdio.h>
#include "controls.h"

bool vive_mp3_stereo_host(uint8_t *,size_t,uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
                          uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_mp3_antialias_host(uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);

static const uint32_t specials[] = {
    0, 0x80000000, 0x3f800000, 0xbf800000, 1, 0x80000001, 0x007fffff, 0x807fffff,
    0x00800000, 0x80800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
    0x7fc03145, 0xffc12654, 0x7f801234, 0xff805678
};
enum { NSPECIAL = sizeof(specials)/sizeof(specials[0]), STEREO_SHAPES = 10, AA_INPUTS = 8, AA_SHAPES = AA_INPUTS + 2 };

static void planes(unsigned shape, uint32_t *l, uint32_t *r)
{
    uint32_t rng = 0xa7b1235u;
    for (unsigned i = 0; i < 576; i++) {
        rng = rng * 1664525 + 1013904223;
        uint32_t x = (rng & 0x807fffffu) | ((80 + rng % 90) << 23);
        uint32_t y = ((rng >> 3) & 0x807fffffu) | ((80 + rng % 70) << 23);
        switch (shape) {
        case 0: break;
        case 1: y = i & 1 ? 0 : 0x80000000u; break;
        case 2: x = specials[i % NSPECIAL]; y = i == 533 ? 1 : 0; break;
        case 3: x = specials[i % NSPECIAL]; y = specials[(i / NSPECIAL + 5) % NSPECIAL]; break;
        case 4: x = (rng & 0x807fffff); y = (rng << 2) & 0x807fffff; break;
        case 5: x = (rng & 0x807fffff) | 0x7f000000; y = x ^ ((i & 1) << 31); break;
        case 6: x = (i & 1) << 31; y = ((i / 2) & 1) << 31; break;
        case 7: case 8: case 9:
            x = specials[14 + (i & 3)];
            y = specials[14 + ((i >> 2) & 3)];
            if ((shape == 8 && i >= 211) || (shape == 9 && (i >= 49 || i % 19 < 5)))
                y = (i & 1) << 31;
            break;
        }
        l[i] = x;
        r[i] = y;
    }
}

#if defined(__aarch64__)
enum { ENVIRONMENTS = 8 };
#else
enum { ENVIRONMENTS = 4 };
#endif

static unsigned seen_controls;

static void controls(unsigned round, unsigned environment)
{
    mpa_test_controls(round,environment & 3);
#if defined(__aarch64__)
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    fpcr = (fpcr & ~(UINT64_C(1) << 25)) | ((uint64_t)(environment >> 2) << 25);
    __asm__ volatile("msr fpcr, %0\n\tisb" : : "r"(fpcr) : "memory");
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    unsigned actual = ((fpcr >> 24) & 1) | ((fpcr & 1) << 1) | (((fpcr >> 25) & 1) << 2);
#elif defined(__x86_64__)
    unsigned csr = _mm_getcsr();
    unsigned actual = ((csr >> 15) & 1) | (((csr >> 6) & 1) << 1);
#else
    unsigned actual = 0;
#endif
    seen_controls |= 1u << actual;
}

static void status_before(unsigned seed)
{
    mpa_test_clear();
    if (seed & 1) feraiseexcept(FE_DIVBYZERO);
}

static unsigned failures[2][AA_SHAPES], reported[2][AA_SHAPES], trials[2];

static void sample_result(unsigned kind, unsigned shape, unsigned init, unsigned mode, unsigned flush,
                          unsigned cpu, unsigned block, unsigned joint, unsigned side,
                          const uint32_t *l, const uint32_t *r, const uint32_t *stock,
                          const uint32_t *got, unsigned fs, unsigned fg, bool ok)
{
    unsigned i = 0;
    while (i < 576 && stock[i] == got[i]) i++;
    if (i == 576 && fs == fg && ok) return;
    failures[kind][shape]++;
    if (reported[kind][shape]++ < 2) {
        unsigned k = i < 576 ? i : 0;
        printf("%s shape=%u init=%u round=%u flush=%u cpu=%u layout=%u mode=%u side=%u i=%u"
               " in=%08x,%08x stock=%08x got=%08x flags=%02x,%02x ok=%d\n",
               kind ? "aa" : "stereo", shape, init, mode, flush, cpu, block, joint, side, i,
               l[k], r[k], stock[k], got[k], fs, fg, ok);
    }
}

static void stereo(unsigned init, unsigned round, unsigned flush, unsigned cpu, unsigned shape,
                   unsigned geometry, unsigned mode, const uint32_t *table)
{
    static const uint8_t cases[][5] = {
        {0, 0, 0, 0, 3}, {1, 2, 1, 0, 5}, {2, 2, 0, 0, 12},
        {3, 0, 0, 1, 164}, {5, 2, 1, 1, 19}, {8, 2, 0, 1, 76}
    };
    const uint8_t *g = cases[geometry];
    uint8_t sf[40]; uint32_t l[576], r[576], sl[576], sr[576], vl[576], vr[576];
    uint64_t count;
    for (unsigned i = 0; i < 40; i++) sf[i] = (i * 7 + 2) % (g[3] ? 18 : 8);
    planes(shape, l, r);
    memcpy(sl,l,sizeof(l)); memcpy(sr,r,sizeof(r)); memcpy(vl,l,sizeof(l)); memcpy(vr,r,sizeof(r));
    status_before(shape);
    mpa_stereo_reference(sl,sr,sf,g[0],g[1],g[2],g[3],g[4],mode,cpu);
    unsigned rs = mpa_test_status();
    status_before(shape);
    bool ok = vive_mp3_stereo_host((uint8_t *)vl,sizeof(vl),(uint8_t *)vr,sizeof(vr),sf,sizeof(sf),
                                  (const uint8_t *)table,256,g[0],g[1],g[2],g[3],g[4],mode,
                                  __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__,mpa_stereo_profile(cpu),&count);
    unsigned vs = mpa_test_status();
    sample_result(0,shape,init,round,flush,cpu,geometry,mode,0,l,r,sl,vl,rs,vs,ok);
    sample_result(0,shape,init,round,flush,cpu,geometry,mode,1,l,r,sr,vr,rs,vs,ok);
    trials[0]++;
}

static void antialias(unsigned round, unsigned flush, unsigned shape, unsigned block, unsigned mixed)
{
    uint32_t l[576], r[576], stock[576], got[576];
    uint8_t scratch[1984]; uint64_t count;
    planes(shape,l,r);
    // Every butterfly gets an independently selected upper and lower value.
    for (unsigned i = 0; i < 576; i++) stock[i] = i % 18 < 9 ? r[i] : l[i];
    if (shape >= AA_INPUTS) {
        for (unsigned b = 1; b < 32; b++) for (unsigned j = 0; j < 8; j++) {
            unsigned pair = (shape - AA_INPUTS) * 248 + (b - 1) * 8 + j;
            stock[18*b-1-j] = specials[pair % NSPECIAL];
            stock[18*b+j] = specials[(pair / NSPECIAL) % NSPECIAL];
        }
    }
    for (unsigned b = 1; b < 32; b++) for (unsigned j = 0; j < 8; j++) {
        unsigned top = 18*b-1-j, bottom = 18*b+j;
        l[top] = l[bottom] = stock[top];
        r[top] = r[bottom] = stock[bottom];
    }
    memcpy(got,stock,sizeof(stock));
    status_before(shape);
    mpa_aa_reference(stock,block,mixed);
    unsigned rs = mpa_test_status();
    status_before(shape);
    bool ok = vive_mp3_antialias_host((uint8_t *)got,sizeof(got),scratch,sizeof(scratch),
                                     block,mixed,__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__,&count);
    unsigned vs = mpa_test_status();
    ok = ok && count == (block == 2 ? mixed : 31);
    sample_result(1,shape,0,round,flush,0,block,mixed,0,l,r,stock,got,rs,vs,ok);
    trials[1]++;
}

int main(void)
{
    uint32_t table[64];
    unsigned distinct_callbacks = mpa_stereo_dispatch();
    for (unsigned init=0; init<4; init++) {
        mpa_test_controls(init,0);
        mpa_stereo_lsf(table);
        for (unsigned round=0; round<4; round++)
            for (unsigned flush=0; flush<ENVIRONMENTS; flush++) {
                controls(round,flush);
                if (!init)
                    for (unsigned shape=0; shape<AA_SHAPES; shape++)
                        for (unsigned block=0; block<4; block++)
                            for (unsigned mixed=0; mixed<2; mixed++) antialias(round,flush,shape,block,mixed);
                for (unsigned shape=0; shape<STEREO_SHAPES; shape++)
                    for (unsigned cpu=0; cpu<2; cpu++)
                        for (unsigned g=0; g<6; g++)
                            for (unsigned joint=1; joint<4; joint++) stereo(init,round,flush,cpu,shape,g,joint,table);
            }
    }
    mpa_test_controls(0,0);
    printf("control profile mask=0x%x distinct scalar/native butterflies=%u profile=%llx/%llx\n", seen_controls, distinct_callbacks,
           (unsigned long long)mpa_stereo_profile(0), (unsigned long long)mpa_stereo_profile(1));
    unsigned total=0;
    for (unsigned k=0; k<2; k++) {
        printf("%s trials=%u differences by shape:",k?"antialias":"stereo",trials[k]);
        for (unsigned s=0;s<(k ? AA_SHAPES : STEREO_SHAPES);s++) {printf(" %u",failures[k][s]);total+=failures[k][s];}
        puts("");
    }
    return total != 0;
}
#endif
