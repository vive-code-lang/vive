/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/float_dsp.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

typedef union { float f[256]; double d[256]; } Plane;
static const char *ops[] = {
    "fmul", "fscale", "fmac", "fadd", "reverse", "window", "butterflies",
    "dmul", "dscale", "dmac", "fdot", "ddot", "fref", "dref"
};
static uint64_t rng;

static uint64_t next(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 7;
    return rng ^= rng << 17;
}

static void fill(Plane *p, int n, int wide, int special, unsigned src)
{
    static const uint64_t d[] = {
        0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x0010000000000000),
        UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000),
        UINT64_C(0x7ff8000000000000), UINT64_C(0xfff0000000000001),
        UINT64_C(0x7fefffffffffffff), UINT64_C(0xffefffffffffffff)
    };
    static const uint32_t f[] = {
        0, 0x80000000, 1, 0x00800000, 0x7f800000, 0xff800000,
        0x7fc00000, 0xff800001, 0x7f7fffff, 0xff7fffff
    };
    for (int i = 0; i < n; i++) {
        uint64_t u = next();
        unsigned j = (i * 3 + src) % 12;
        unsigned payload = src * 256 + i + 1;
        const unsigned ternary[] = { 1, 3, 9, 27 };
        unsigned operand = (i / ternary[src]) % 3;
        /* Give each source an independent finite, signed quiet-NaN or
         * signed signaling-NaN operand. A pair can carry competing payloads. */
        unsigned product_operand = (src == 2 ? i / 5 : i + src) % 5;
        if (wide) {
            uint64_t bits = (u & UINT64_C(0x800fffffffffffff)) |
                            ((UINT64_C(1008) + ((u >> 53) & 31)) << 52);
            if (special == 6) {
                if (product_operand) bits = ((uint64_t)(!(product_operand & 1)) << 63) |
                    UINT64_C(0x7ff0000000000000) | ((uint64_t)(product_operand <= 2) << 51) | payload;
            } else if (special == 4) {
                if (operand) bits = (operand == 1 ? UINT64_C(0x7ff8000000000000) : UINT64_C(0xfff0000000000000)) | payload;
            } else if (special == 5) {
                bits = src == 1 || src == 2 ? UINT64_C(0x3ff0000000000001) : UINT64_C(0xbff0000000000002);
            } else if (special && j < 10) {
                bits = d[j] | ((j == 6 || j == 7) ? payload : 0);
            }
            memcpy(&p->d[i], &bits, 8);
        } else {
            uint32_t bits = ((uint32_t)u & 0x807fffff) | ((112 + ((u >> 53) & 31)) << 23);
            if (special == 6) {
                if (product_operand) bits = ((uint32_t)(!(product_operand & 1)) << 31) |
                    0x7f800000 | ((uint32_t)(product_operand <= 2) << 22) | payload;
            } else if (special == 4) {
                if (operand) bits = (operand == 1 ? 0x7fc00000 : 0xff800000) | payload;
            } else if (special == 5) {
                bits = src == 1 || src == 2 ? 0x3f800001 : 0xbf800002;
            } else if (special && j < 10) {
                bits = f[j] | ((j == 6 || j == 7) ? payload : 0);
            }
            memcpy(&p->f[i], &bits, 4);
        }
    }
}

static void observe(const AVFloatDSPContext *s, unsigned op, int n, unsigned alias,
                    int mode, int special, unsigned cpu)
{
    _Alignas(64) Plane storage[4];
    int wide = op == 7 || op == 8 || op == 9 || op == 11 || op == 13;
    int elements = n > 0 ? n : 0;
    int written = (op == 5 || op == 6) ? 2 * elements : elements;
    if (op >= 10) written = 1;
    rng = UINT64_C(0x8f733145a146b387) ^ n ^ (op << 16);
    for (unsigned i = 0; i < 4; i++) fill(&storage[i], 2 * elements, wide, special, i);
    Plane *d = &storage[0];
    Plane *a = alias & 1 ? d : &storage[1];
    Plane *b = alias & 2 ? d : &storage[2];
    Plane *c = alias & 4 ? d : &storage[3];
    const float *window_b = alias & 8 ? d->f + n : b->f;
    if (special == 3) {
        /* The SSE horizontal sum doubles two high register lanes whose
         * results are discarded. One can overflow even when the dot fits. */
        for (int i = 0; i < n; i++) {
            a->f[i] = av_int2float(i == (n == 4 ? 2 : 10) ? 0x7f7fffff : 0);
            b->f[i] = 1.0f;
        }
    }
    float sf = av_int2float(special == 4 ? 0x7fc00cc1 : special == 2 ? 0xff800ac1 : 0x3f800001);
    double sd = av_int2double(special == 4 ? UINT64_C(0x7ff8000000000cc1) : special == 2 ? UINT64_C(0xfff0000000000ac1) : UINT64_C(0x3ff0000000000001));
    feclearexcept(FE_ALL_EXCEPT);
    switch (op) {
    case 0: s->vector_fmul(d->f, a->f, b->f, n); break;
    case 1: s->vector_fmul_scalar(d->f, a->f, sf, n); break;
    case 2: s->vector_fmac_scalar(d->f, a->f, sf, n); break;
    case 3: s->vector_fmul_add(d->f, a->f, b->f, c->f, n); break;
    case 4: s->vector_fmul_reverse(d->f, a->f, b->f, n); break;
    case 5: s->vector_fmul_window(d->f, a->f, window_b, c->f, n); break;
    case 6: s->butterflies_float(d->f, b->f, n); break;
    case 7: s->vector_dmul(d->d, a->d, b->d, n); break;
    case 8: s->vector_dmul_scalar(d->d, a->d, sd, n); break;
    case 9: s->vector_dmac_scalar(d->d, a->d, sd, n); break;
    case 10: d->f[0] = s->scalarproduct_float(a->f, b->f, n); break;
    case 11: d->d[0] = s->scalarproduct_double(a->d, b->d, n); break;
    case 12: d->f[0] = ff_scalarproduct_float_c(a->f, b->f, n); break;
    case 13: d->d[0] = ff_scalarproduct_double_c(a->d, b->d, elements); break;
    }
    int flags = fetestexcept(FE_ALL_EXCEPT);
    printf("%u %s %d %u %d %d %x", cpu, ops[op], n, alias, mode, special, flags);
    for (int i = 0; i < written; i++) {
        if (wide) printf(" %016" PRIx64, av_double2int(d->d[i]));
        else if (op == 6 && i >= n) printf(" %08" PRIx32, av_float2int(b->f[i - n]));
        else printf(" %08" PRIx32, av_float2int(d->f[i]));
    }
    putchar('\n');
}

int main(void)
{
    int flags = av_get_cpu_flags();
    int masks[] = { 0,
#if defined(__x86_64__) || defined(__i386__)
        flags & (AV_CPU_FLAG_MMX | AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2),
        flags & ~(AV_CPU_FLAG_FMA3 | AV_CPU_FLAG_FMA4),
#elif defined(__arm__)
        flags & ~AV_CPU_FLAG_NEON,
#elif defined(__powerpc__)
        flags & ~AV_CPU_FLAG_VSX,
#endif
#if defined(__riscv_vector) && defined(__riscv_zba) && defined(__riscv_zbb) && defined(__riscv_zbs)
        flags | AV_CPU_FLAG_RVB | AV_CPU_FLAG_RVV_F32 | AV_CPU_FLAG_RVV_F64,
#endif
        flags };
    int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    int sizes[] = { 16, 32, 48, 64, 80 };
    for (unsigned cpu = 0; cpu < sizeof(masks) / sizeof(*masks); cpu++) {
        av_force_cpu_flags(masks[cpu]);
        AVFloatDSPContext *s = avpriv_float_dsp_alloc(1);
        if (!s) return 1;
        for (int m = 0; m < 4; m++) {
            fesetround(modes[m]);
            for (unsigned op = 0; op < 14; op++) {
                unsigned mask = op == 5 ? 15 : op == 3 ? 7 :
                                op == 0 || op == 4 || op == 7 ? 3 :
                                op == 1 || op == 2 || op == 8 || op == 9 ? 1 : 0;
                for (unsigned alias = 0; alias <= mask; alias++) {
                    if ((alias & 10) == 10) continue;
                    for (int special = 0; special < 4; special++)
                        for (unsigned i = 0; i < sizeof(sizes) / sizeof(*sizes); i++)
                            observe(s, op, sizes[i], alias, m, special == 3 ? 4 : special, cpu);
                    if (op == 0 || op == 7)
                        observe(s, op, 32, alias, m, 6, cpu);
                }
                if (op == 2 || op == 3 || op == 5 || op == 9)
                    observe(s, op, 16, 0, m, 5, cpu);
                if (op == 5 || op == 6 || op == 10) {
                    int tails[] = { 4, 12, 20, 28 };
                    for (unsigned i = 0; i < sizeof(tails) / sizeof(*tails); i++) {
                        observe(s, op, tails[i], 0, m, 0, cpu);
                        if (op == 5) observe(s, op, tails[i], 2, m, 0, cpu);
                    }
                }
                if (op == 10) {
                    observe(s, op, 4, 0, m, 3, cpu);
                    observe(s, op, 16, 0, m, 3, cpu);
                }
                if (op >= 12) {
                    int tails[] = { 0, 1, 3, 7, 15, 33 };
                    for (unsigned i = 0; i < sizeof(tails) / sizeof(*tails); i++)
                        observe(s, op, tails[i], 0, m, 0, cpu);
                }
            }
        }
        av_free(s);
        s = avpriv_float_dsp_alloc(0);
        if (!s) return 1;
        for (int m = 0; m < 4; m++) {
            fesetround(modes[m]);
            for (int special = 0; special < 2; special++)
                observe(s, 5, 16, 2, m, special, cpu + 256);
        }
        av_free(s);
    }
    return 0;
}
