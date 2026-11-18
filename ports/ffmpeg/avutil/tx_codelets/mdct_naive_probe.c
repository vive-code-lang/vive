/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"

static const FFTXCodelet *stock_codelet(int inverse)
{
    const FFTXCodelet *const *entry = TX_NAME(ff_tx_codelet_list);
    for (; *entry; ++entry)
        if ((*entry)->type == TX_TYPE(MDCT) && (*entry)->prio == FF_TX_PRIO_MIN &&
            (*entry)->flags & (inverse ? FF_TX_INVERSE_ONLY : FF_TX_FORWARD_ONLY))
            return *entry;
    return NULL;
}

static int stock_table(AVTXContext *s, int *map) { return TX_TAB(ff_tx_mdct_gen_exp)(s, map); }
#undef TX_NAME
#undef TX_TAB
#define TX_NAME(name) probe_##name
#define TX_TAB(name) probe_##name
#if defined(TX_FLOAT)
#define VIVE_TX_ROOT(name) name##_f32
#elif defined(TX_DOUBLE)
#define VIVE_TX_ROOT(name) name##_f64
#else
#define VIVE_TX_ROOT(name) name##_q31
#endif
int probe_ff_tx_mdct_gen_exp(AVTXContext *, int *);
#include "mdct_naive_adapter.h"

#ifdef TX_DOUBLE
typedef uint64_t GainBits;
static const GainBits gains[] = { 0, UINT64_C(0x8000000000000000), UINT64_C(0x3ff0000000000000),
    UINT64_C(0x3fe0000000000000), UINT64_C(0xbfe8000000000000), UINT64_C(0x3ff0000000000001),
    1, UINT64_C(0x4080000000000000), UINT64_C(0x7ff0000000000000), UINT64_C(0x7ff8000000000067),
    UINT64_C(0x7ff0000000000067), UINT64_C(0x7fefffffffffffff) };
#else
typedef uint32_t GainBits;
static const GainBits gains[] = { 0, 0x80000000, 0x3f800000, 0x3f000000, 0xbf400000, 0x3f800001,
                                   1, 0x44000000, 0x7f800000, 0x7fc00067, 0x7f800067, 0x7f7fffff };
#endif

struct observations { unsigned total, mismatches; };
static struct observations checks[3];
static uint64_t raw(TXSample x) { uint64_t v = 0; memcpy(&v, &x, sizeof(x)); return v; }

static void compare(int which, const TXSample *stock, const TXSample *checked, size_t count,
                    int status1, int status2, int fe1, int fe2, int err1, int err2,
                    int n, int inv, int stride, int mode, int gain)
{
    size_t i = 0;
    while (i < count && !memcmp(stock+i, checked+i, sizeof(*stock))) ++i;
    ++checks[which].total;
    if (i == count && status1 == status2 && fe1 == fe2 && err1 == err2) return;
    if (checks[which].mismatches++ < 4)
        fprintf(stderr, "stage %d n %d inv %d pitch %d mode %d gain %d slot %zd %llx/%llx status %d/%d fe %x/%x errno %d/%d\n",
                which, n, inv, stride, mode, gain, i,
                (unsigned long long)(i < count ? raw(stock[i]) : 0),
                (unsigned long long)(i < count ? raw(checked[i]) : 0),
                status1, status2, fe1, fe2, err1, err2);
}

static void fill(TXSample *src, int count, int regime)
{
    uint32_t seed = 0x32d873ed;
    for (int i = 0; i < count; ++i) {
        seed = seed * 1664525u + 1013904223u;
#if defined(TX_INT32)
        int32_t x = seed;
        src[i] = regime == 0 ? (x >> 5) : regime == 1 ? (i & 1 ? INT32_MAX : INT32_MIN) : x;
#else
        if (regime == 2) {
            GainBits v = gains[(i + 1) % FF_ARRAY_ELEMS(gains)];
            memcpy(src + i, &v, sizeof(v));
        } else {
            src[i] = regime ? (TXSample)ldexp((int32_t)seed, (i % 25) * 2 - 48) : (int32_t)seed / 2147483648.0;
        }
#endif
    }
}

#define OBSERVE(statement, status, exceptions, error) do { \
    feclearexcept(FE_ALL_EXCEPT); errno = 0; status = (statement); \
    error = errno; exceptions = fetestexcept(FE_ALL_EXCEPT); \
} while (0)

int main(void)
{
    const int lengths[] = {2, 4, 6, 14, 22, 32, 38, 62};
    const int modes[] = {FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD, FE_DOWNWARD};
    const int width = sizeof(TXSample);
    const int pitches[] = {0, width, 2*width, 3*width, -width, -3*width,
                           1, width+1, 2*width-1, -1, -width-1, -2*width+1};
    const FFTXCodelet *codelets[] = {stock_codelet(0), stock_codelet(1)};
    if (!codelets[0] || !codelets[1]) return 2;
    for (unsigned l=0; l<FF_ARRAY_ELEMS(lengths); l++) for (int inv=0; inv<2; inv++)
    for (unsigned m=0; m<FF_ARRAY_ELEMS(modes); m++) for (unsigned g=0; g<FF_ARRAY_ELEMS(gains); g++) {
        int n = lengths[l], rc1, rc2, fe1, fe2, err1, err2, map[31];
        AVTXContext a = {.len=n, .inv=inv}, b = a;
        SCALE_TYPE scale; memcpy(&scale, &gains[g], sizeof(scale));
        fesetround(modes[m]);
        OBSERVE(codelets[inv]->init(&a,codelets[inv],0,NULL,n,inv,&scale),rc1,fe1,err1);
        OBSERVE(probe_ff_tx_mdct_naive_init(&b,codelets[inv],0,NULL,n,inv,&scale),rc2,fe2,err2);
        int changed = memcmp(&a.scale_d,&b.scale_d,sizeof(a.scale_d)) ||
                      memcmp(&a.scale_f,&b.scale_f,sizeof(a.scale_f));
        compare(0,NULL,NULL,0,rc1,rc2|changed,fe1,fe2,err1,err2,n,inv,0,m,g);
        for (int i=0; i<n/2; i++) map[i] = n/2-1-i;
        for (int perm=0; perm<2; perm++) {
            int *pre = perm ? map : NULL;
            OBSERVE(stock_table(&a,pre),rc1,fe1,err1);
            OBSERVE(probe_ff_tx_mdct_gen_exp(&b,pre),rc2,fe2,err2);
            compare(1,(TXSample *)a.exp,(TXSample *)b.exp,(size_t)n*(1+perm),
                    rc1,rc2,fe1,fe2,err1,err2,n,inv,perm,m,g);
            av_freep(&a.exp); av_freep(&b.exp);
        }
        for (unsigned p=0; p<FF_ARRAY_ELEMS(pitches); p++) for (int regime=0; regime<3; regime++) {
            TXSample input[256], expected[256], actual[256], flat[128], reference[128];
            int pitch=pitches[p], start = pitch < 0 ? (n-1)*(-pitch) : 0;
            /* The public API specifies byte spacing and no overlapping-output
             * write order. Use unmodified contiguous stock as the oracle. */
            if (!inv && abs(pitch) < width) continue;
            fill(input,256,regime);
            memset(expected,0xa5,sizeof(expected)); memcpy(actual,expected,sizeof(expected));
            uint8_t *strided=(uint8_t *)input+start, *target=(uint8_t *)actual+start;
            if (inv)
                for (int i=0; i<n; i++) memcpy(flat+i,strided+i*pitch,width);
            av_tx_fn cb=inv ? probe_ff_tx_mdct_naive_inv : probe_ff_tx_mdct_naive_fwd;
            OBSERVE((codelets[inv]->function(&a,reference,inv ? flat : input,width),0),rc1,fe1,err1);
            OBSERVE((cb(&b,inv ? (void *)actual : target,inv ? (void *)strided : input,pitch),0),rc2,fe2,err2);
            if (inv) memcpy(expected,reference,n*width);
            else for (int i=0; i<n; i++) memcpy((uint8_t *)expected+start+i*pitch,reference+i,width);
            compare(2,expected,actual,256,rc1,rc2,fe1,fe2,err1,err2,n,inv,pitch,m,g);
        }
    }
    int fail = 0;
    for (int i=0; i<3; i++) {
        printf("%s %u cases, %u differences\n",i==0 ? "init" : i==1 ? "tables" : "transforms",
               checks[i].total, checks[i].mismatches);
        fail |= !!checks[i].mismatches;
    }
    return fail;
}
