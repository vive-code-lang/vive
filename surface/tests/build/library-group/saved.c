/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_entry.h"

int main(void) {
    struct vive_entry_result result = vive_entry();
    return !(result.ok && result.out_left == 33 && result.out_right == 31);
}
