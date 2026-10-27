/* Exercise checked JFIF exports with both packet and output ending at inaccessible pages. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "jfif_vive.h"
#include "libavcodec/jpegtables.h"

static uint8_t *guarded_end(size_t capacity)
{
    size_t page = sysconf(_SC_PAGESIZE);
    size_t bytes = (capacity + page - 1) / page * page;
    uint8_t *base = mmap(NULL, bytes + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(base != MAP_FAILED);
    assert(!mprotect(base + page, bytes, PROT_READ | PROT_WRITE));
    return base + page + bytes;
}

static void shape(uint8_t *end, size_t n, unsigned declared, unsigned marker)
{
    uint8_t *p = end - n;
    uint8_t header[] = { 0xff, 0xd8, marker >> 8, marker, declared >> 8, declared };
    memcpy(p, header, n < sizeof header ? n : sizeof header);
    size_t begin = marker == 0xffe0 ? declared + 4 : 2;
    uint64_t skip, size, reason;
    assert(vive_jfif_shape(p, n, &skip, &size, &reason));
    if (n < 12 || n < begin)
        assert(reason == 1 && skip == 0 && size == 0);
    else
        assert(!reason && skip == begin && size == 440 + n - begin);
}

static bool header(uint8_t *dst, size_t cap)
{
    return vive_jfif_header(dst, cap, ff_mjpeg_bits_dc_luminance + 1, 16,
                            ff_mjpeg_bits_dc_chrominance + 1, 16, ff_mjpeg_val_dc, 12,
                            ff_mjpeg_bits_ac_luminance + 1, 16, ff_mjpeg_val_ac_luminance, 162,
                            ff_mjpeg_bits_ac_chrominance + 1, 16, ff_mjpeg_val_ac_chrominance, 162);
}

int main(void)
{
    uint8_t *in = guarded_end(65540), *out = guarded_end(440 + 65540), *prefix = guarded_end(440);
    unsigned shapes = 0, writes = 0, refused = 0;
    for (unsigned declared = 0; declared <= 65535; declared++) {
        size_t begin = declared + 4;
        const size_t lengths[] = { 11, 12, begin - 1, begin, begin + 1 };
        for (unsigned i = 0; i < sizeof lengths / sizeof *lengths; i++, shapes++)
            shape(in, lengths[i], declared, 0xffe0);
    }
    for (size_t n = 0; n < 49; n++, shapes++)
        shape(in, n, 65535, 0xffe1);
    for (size_t cap = 0; cap < 440; cap++)
        assert(!header(prefix - cap, cap));
    assert(header(prefix - 440, 440));
    const size_t tails[] = { 0, 1, 7, 8, 15, 16, 31, 63, 4096, 65535 };
    for (unsigned i = 0; i < sizeof tails / sizeof *tails; i++) {
        size_t tail = tails[i], n = 2 + tail, total = 440 + tail;
        uint8_t *packet = in - n, *dest = out - total;
        for (size_t j = 0; j < n; j++)
            packet[j] = (uint8_t)(j * 37);
        assert(vive_jfif_write(packet, n, prefix - 440, 440, dest, total, 2));
        assert(!memcmp(dest + 440, packet + 2, tail));
        assert(dest[24] == 0 && dest[53] == 1 && dest[82] == 16 && dest[261] == 17);
        writes++;
        for (size_t cap = 0; cap < 440; cap++, refused++)
            assert(!vive_jfif_write(packet, n, prefix - 440, 440, out - cap, cap, 2));
        assert(!vive_jfif_write(packet, n, prefix - 440, 440, out - total + 1, total - 1, 2));
        assert(!vive_jfif_write(packet, n, prefix - 439, 439, dest, total, 2));
        refused++;
    }
    printf("%u length decisions, %u writes, %u short destinations, 440 short header outputs and 10 short header inputs\n",
           shapes, writes, refused);
}
