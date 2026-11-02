#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include "libavutil/eval.h"
#include "libavutil/intfloat.h"

int main(void)
{
    const char *names[] = {"X", "Y", NULL};
    const char *expressions[] = {"bitand(X,Y)", "bitor(X,Y)", "-bitor(X,Y)"};
    int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    AVExpr *tree[3] = {NULL};
    uint64_t a, b;
    for (int i = 0; i < 3; i++)
        if (av_expr_parse(&tree[i], expressions[i], names, NULL, NULL,
                          NULL, NULL, 0, NULL) < 0)
            return 2;
    while (scanf("%" SCNx64 " %" SCNx64, &a, &b) == 2) {
        double arguments[] = { av_int2double(a), av_int2double(b) };
        for (int mode = 0; mode < 4; mode++) {
            fesetround(modes[mode]);
            for (int op = 0; op < 3; op++) {
                feclearexcept(FE_ALL_EXCEPT);
                double result = av_expr_eval(tree[op], arguments, NULL);
                int flags = fetestexcept(FE_ALL_EXCEPT);
                printf("%016" PRIx64 " %016" PRIx64 " %d %d %016" PRIx64 " %d%d%d%d%d\n",
                       a, b, mode, op, av_double2int(result),
                       !!(flags & FE_INVALID), !!(flags & FE_DIVBYZERO),
                       !!(flags & FE_OVERFLOW), !!(flags & FE_UNDERFLOW),
                       !!(flags & FE_INEXACT));
            }
        }
    }
    for (int i = 0; i < 3; i++)
        av_expr_free(tree[i]);
    return ferror(stdin);
}
