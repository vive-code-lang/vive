/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "encode/native.h"
#include "recode/parallel.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

/* Call the exported job as a native client with visibly distinct prior results. */
static bool inspect_job(uint64_t limit, uint64_t *frames, uint64_t *packets)
{
    uint64_t received = UINT64_C(0xdec0de1234567890), written = UINT64_C(0xbadc0de876543210);
    bool ok = vp_job(limit, &received, &written);
    printf("%d %016" PRIx64 " %016" PRIx64 "\n", ok, received, written);
    if (ok) {
        *frames = received;
        *packets = written;
    }
    return ok;
}

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    return ve_run_job(argv[1], argv[2], true, true, 1, strtoull(argv[3], NULL, 10),
                      inspect_job, "parallel recode refused");
}
