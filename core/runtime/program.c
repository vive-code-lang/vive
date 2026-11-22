// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include "program-entry.h"

#ifdef VV_OS
void vv_os_init(int argc, char **argv);
#endif

int main(int argc, char **argv) {
#ifdef VV_OS
    vv_os_init(argc, argv);
#else
    (void)argc;
    (void)argv;
#endif
#ifdef VV_STATUS
    uint64_t status;
    if (!vive_program(&status)) return EXIT_FAILURE;
    return status <= 255 ? (int)status : EXIT_FAILURE;
#else
    return vive_program() ? EXIT_SUCCESS : EXIT_FAILURE;
#endif
}
