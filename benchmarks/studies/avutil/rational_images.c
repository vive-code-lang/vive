/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include "subjects/rational/inputs.h"

int main(void)
{
    prepare();
    for (unsigned i = 0; i < SIZE; ++i) {
        data[0] = data[i];
        AVRational q;
        int exact = av_reduce(&q.num, &q.den, data[0].n, data[0].d, data[0].bound);
        uint64_t output[11] = {pack(q), (unsigned)exact};
        for (int op = 1; op < 10; ++op)
            output[op + 1] = time_calls(op, 1);
        if (fwrite(output, sizeof(output), 1, stdout) != 1)
            return 1;
    }
    return 0;
}
