/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_entry.h"

int main(void) {
    struct vive_entry_result pair = vive_entry(18);
    struct vive_entry_result error = vive_entry(0);
    return !(pair.ok && !pair.refused && pair.out_low == 2 && pair.out_high == 1
             && !error.ok && error.refused && error.out_low == 7);
}
