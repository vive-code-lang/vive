/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive.h"

int main(void) {
    struct vv_host_Point point = {41};
    struct vive_dynamic_result read = vive_dynamic(&point, 1, 0);
    struct vive_guarded_result next = vive_guarded(&point, 1, 0);
    return !(read.ok && next.ok && read.out_result == 41 && next.out_result == 42);
}
