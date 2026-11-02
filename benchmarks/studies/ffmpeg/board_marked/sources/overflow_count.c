#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>

bool vive_mkv_tag_microseconds(const uint8_t *, size_t, uint64_t *);

int main(int argc, char **argv)
{
    size_t length = strtoul(argv[1], NULL, 10);
    uint8_t *text = malloc(length);
    uint64_t result = 123;
    memset(text, '9', length);
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    bool ok = vive_mkv_tag_microseconds(text, length, &result);
    CALLGRIND_STOP_INSTRUMENTATION;
    free(text);
    return argc != 2 || !ok || result != 0;
}
