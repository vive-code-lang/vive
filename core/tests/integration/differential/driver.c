// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "vive_run.abi.h"

/* Stage a word even on refusal. The fresh output should stay private on
   that exit, while writes to the caller's byte window remain visible. */
bool vf_put(uint8_t *data, size_t size, uint64_t index, uint64_t value, uint64_t *next) {
    *next = value + index;
    if (index >= size) return false;
    data[index] = (uint8_t)value;
    return (value & 15) != 13;
}

int main(void) {
    uint64_t fields[3];
    while (fread(fields, sizeof(fields), 1, stdin)) {
        size_t size = fields[0];
        uint8_t *data = size ? malloc(size) : NULL;
        if (size && fread(data, 1, size, stdin) != size) return 1;
        uint64_t result = UINT64_MAX;
        bool ok = vive_run(data, size, fields[1], fields[2], &result);
        printf("%d %" PRIu64 " ", (int)ok, result);
        for (size_t i = 0; i < size; ++i) printf("%02x", (unsigned)data[i]);
        putchar('\n');
        free(data);
    }
    return ferror(stdin) || ferror(stdout);
}
