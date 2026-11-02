/* Replay only the horizontal interior of the original, saved FFmpeg HD gray frame. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#define VIVE_SOBEL_FMA_ROW 1
#include "vive_sobel.h"

enum { width = 1920, height = 1080, pixels = width * height };
#ifndef REPLAY_HEIGHT
#define REPLAY_HEIGHT height
#endif
static unsigned char source[pixels], expected[pixels], result[pixels];

int main(int argc, char **argv) {
    assert(argc == 3);
    FILE *input = fopen(argv[1], "rb"), *answer = fopen(argv[2], "rb");
    assert(input && answer);
    assert(fread(source, 1, pixels, input) == pixels);
    assert(fread(expected, 1, pixels, answer) == pixels);
    fclose(input); fclose(answer);
    CALLGRIND_START_INSTRUMENTATION;
    for (size_t y = 1; y + 1 < REPLAY_HEIGHT; ++y) {
        const unsigned char *mid = source + y * width;
        bool ok = vive_sobel_icl_fma(mid - width, width, mid, width, mid + width, width,
                                     result + y * width + 1, width - 2, 0, 1, 2, 0x3f600000, 0xbf000000);
        assert(ok);
    }
    CALLGRIND_STOP_INSTRUMENTATION;
    for (size_t y = 1; y + 1 < REPLAY_HEIGHT; ++y) {
        size_t start = y * width + 1;
        if (memcmp(result + start, expected + start, width - 2)) {
            for (size_t x = 0; x < width-2; ++x)
                if (result[start+x] != expected[start+x]) {
                    fprintf(stderr, "row %zu col %zu got %u expected %u\n", y, x+1, result[start+x], expected[start+x]);
                    return 1;
                }
        }
    }
    printf("%u rows, %u exact original interior bytes\n", REPLAY_HEIGHT - 2, (REPLAY_HEIGHT - 2) * (width - 2));
}
