/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Reuse the historical context, fixture, cursor, complete comparison and timer. */
#define main historical_fir_main
#include "fir.c"
#undef main
#include <inttypes.h>

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    int id = atoi(argv[1]), arm = atoi(argv[2]), reps = atoi(argv[3]);
    if ((id != 5 && id != 7) || (arm != 0 && arm != 1) || reps <= 0) return 2;
    int cpu = av_get_cpu_flags();
    if (id == 7 && !(cpu & AV_CPU_FLAG_FMA3)) {
        fprintf(stderr, "The historical FMA3 dispatch requires an x86 host with FMA3.\n");
        return 2;
    }
    Case c = prepare(cpu, id);
    Cursor expected = call(&c, 0);
    uint8_t *gold = aligned_bytes(c.output_len);
    memcpy(gold, c.output, c.output_len);
    memset(c.output, 0xa5, c.output_len);
    Cursor actual = call(&c, 1);
    if (actual.used != expected.used || actual.index != expected.index ||
        actual.fraction != expected.fraction || memcmp(c.output, gold, c.output_len)) {
        fprintf(stderr, "Complete FIR output or cursor differs from the selected FFmpeg callback.\n");
        return 1;
    }
    uint64_t elapsed = sample(&c, arm, reps, &expected, gold);
    printf("%" PRIu64 " %d %" PRIxPTR " %zu %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           elapsed, cpu, (uintptr_t)c.stock, c.output_len, expected.used, expected.index, expected.fraction);
    free(gold); free(c.source); free(c.bank); free(c.output);
    return 0;
}
