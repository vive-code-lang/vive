/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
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
        } else return 1;
    }
    return ferror(stdin) || ferror(stdout);
}
