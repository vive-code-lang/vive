#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

bool vive_typed_session(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

bool typed_read_octet(uint64_t *byte) {
    int c = getchar();
    if (c == EOF && ferror(stdin)) return false;
    *byte = c == EOF ? 256 : (uint64_t)c;
    return true;
}

bool typed_write_octet(uint64_t byte) {
    return putchar((int)byte) != EOF;
}

bool typed_flush(void) {
    return fflush(stdout) == 0;
}

int main(void) {
    uint8_t input[255], scratch[64], reply[67];
    uint64_t replies;
    return vive_typed_session(input, sizeof input, scratch, sizeof scratch, reply, sizeof reply, &replies) ? 0 : 1;
}
