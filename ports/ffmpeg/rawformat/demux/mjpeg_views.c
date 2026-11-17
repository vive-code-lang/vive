/* Allocate exact views so both optional padding and result custody are observable. */
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "raw_demux_vive.h"

int main(void)
{
    static const uint8_t ct[] = "\r\nContent-Type: image/jpeg\r\n";
    static const uint8_t frame[] = { 0xff,0xd8,0xff,0xc0,0,2,0xff,0xda,0,2,0xff,0xd9 };
    uint8_t buffer[192] = {0};
    const size_t ct_size = sizeof(ct) - 1;
    for (size_t start = 0; start <= 101; start++) {
        memset(buffer, 0x20, sizeof(buffer));
        memcpy(buffer + start, ct, ct_size);
        size_t end = start + ct_size;
        for (int i = 0; i < 3; i++, end += sizeof(frame))
            memcpy(buffer + end, frame, sizeof(frame));
        for (size_t n = 0; n <= end; n++) {
            uint8_t *data = n ? malloc(n) : NULL;
            uint64_t score;
            if (n)
                memcpy(data, buffer, n);
            assert(vive_raw_mjpeg_probe(data, n, ct, ct_size, 50, &score));
            if (n == end)
                assert(score == (start < 100 ? 50 : 25));
            free(data);
        }
    }
    uint64_t result = 123;
    assert(!vive_raw_mjpeg_probe(NULL, 1, ct, ct_size, 50, &result) && result == 123);
    assert(!vive_raw_mjpeg_probe((const uint8_t *)&result, sizeof(result), ct, ct_size, 50, &result));
    assert(result == 123);
    return 0;
}
