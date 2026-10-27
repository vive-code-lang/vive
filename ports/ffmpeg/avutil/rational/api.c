/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <fenv.h>
#include <string.h>
#include <stdlib.h>
#ifdef __x86_64__
#include <xmmintrin.h>
#endif
#ifdef CHECKED_RATIONAL
#include "vive_rational.h"
#endif
#include <stdio.h>
#include "libavutil/rational.h"

int main(void)
{
    int64_t a, b, c, d;
    char op;
    while (scanf(" %c %"SCNd64" %"SCNd64" %"SCNd64" %"SCNd64, &op, &a, &b, &c, &d) == 5) {
        if (op == 'r') {
            int n, den;
            int exact = av_reduce(&n, &den, a, b, c);
            printf("%d %d %d\n", n, den, exact);
        } else if (op == 'q') {
            AVRational lhs = { a, b }, rhs = { c, d };
            AVRational m = av_mul_q(lhs, rhs), v = av_div_q(lhs, rhs);
            AVRational sum = av_add_q(lhs, rhs), diff = av_sub_q(lhs, rhs);
            printf("%d %d %d %d %d %d %d %d\n", m.num, m.den, v.num, v.den,
                   sum.num, sum.den, diff.num, diff.den);
        } else if (op == 'd' || op == 'x' || op == 'e' || op == 's' || op == 'j') {
            static const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
            uint64_t bits = a;
            double value;
            memcpy(&value, &bits, sizeof(value));
            if (c < 0 || c > 10 || fesetround(modes[c < 4 ? c : 0]))
                return 1;
#ifdef __x86_64__
            unsigned saved = _mm_getcsr();
            unsigned short old_cw, cw;
            __asm__ volatile("fnstcw %0" : "=m"(old_cw));
            if (c >= 4 && c <= 6)
                _mm_setcsr(saved | (c == 4 ? 0x8000 : c == 5 ? 0x40 : 0x8040));
            if (c == 7 || c == 9) {
                cw = c == 7 ? old_cw | 0x400 : old_cw & ~1u;
                __asm__ volatile("fldcw %0" : : "m"(cw));
            } else if (c == 8 || c == 10) {
                _mm_setcsr(c == 8 ? saved | 0x2000 : saved & ~0x80u);
            }
#endif
            int expected_round = fegetround();
            if (op == 'x') {
#ifdef CHECKED_RATIONAL
                uint64_t n = 123, den = 456;
                int ok = vive_av_d2q(bits, b, &n, &den);
                printf("%d %"PRIu64" %"PRIu64"\n", ok, n, den);
#else
                return 1;
#endif
            } else if (op == 'j') {
                printf("%"PRIu32"\n", av_q2intfloat((AVRational){a,b}));
            } else {
                if (op == 'e' || op == 's') feclearexcept(FE_ALL_EXCEPT);
                if (op == 's') feraiseexcept(FE_DIVBYZERO);
                AVRational frac = av_d2q(value, b);
                printf("%d %d %d", frac.num, frac.den, fegetround() == expected_round);
                if (op == 'e' || op == 's') printf(" %d", fetestexcept(FE_ALL_EXCEPT));
                putchar('\n');
            }
#ifdef __x86_64__
            _mm_setcsr(saved);
            __asm__ volatile("fldcw %0" : : "m"(old_cw));
#endif
            if (fesetround(FE_TONEAREST))
                return 1;
        } else if (op == 'f') {
            printf("%"PRIu32"\n", av_q2intfloat((AVRational){ a, b }));
        } else if (op == 'n') {
            int cn, cd;
            if (scanf("%d %d", &cn, &cd) != 2)
                return 1;
            printf("%d\n", av_nearer_q((AVRational){a,b}, (AVRational){c,d}, (AVRational){cn,cd}));
        } else if (op == 'l' || op == 'B' || op == 'L') {
            AVRational *list = calloc(c + 1, sizeof(*list));
            for (int i = 0; i < c; ++i)
                if (scanf("%d %d", &list[i].num, &list[i].den) != 2)
                    return 1;
            if (op == 'l') {
                printf("%d\n", av_find_nearest_q_idx((AVRational){a,b}, list));
            } else {
#ifdef CHECKED_RATIONAL
                unsigned char *bytes = calloc(c + 1, 8);
                uint64_t result = UINT64_MAX;
                for (int i=0; i<c; ++i) {
                    uint32_t words[2] = {list[i].num, list[i].den};
                    for (int j=0; j<8; ++j)
                        bytes[8*i+j] = words[j/4] >> (8*(op == 'B' ? 3 - j%4 : j%4));
                }
                if (!vive_av_find_nearest_q_idx(a,b,bytes,c*8,op=='B',&result))
                    return 1;
                printf("%"PRIu64"\n", result);
                free(bytes);
#else
                return 1;
#endif
            }
            free(list);
        } else if (op == 'g') {
            int limit, dn, dd;
            if (scanf("%d %d %d", &limit, &dn, &dd) != 3)
                return 1;
            AVRational frac = av_gcd_q((AVRational){a,b}, (AVRational){c,d},
                                       limit, (AVRational){dn,dd});
            printf("%d %d\n", frac.num, frac.den);
        } else return 1;
    }
    return ferror(stdin) || ferror(stdout);
}
