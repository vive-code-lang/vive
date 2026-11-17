/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/md5.h"
#include "hevc_frame_output.h"

int main(void)
{
    unsigned checks = 0;
    for (unsigned wide = 0; wide < 2; wide++)
    for (unsigned big = 0; big < 2; big++)
    for (unsigned reverse = 0; reverse < 2; reverse++)
    for (unsigned height = 1; height <= 5; height++)
    for (unsigned width = 1; width <= 65; width += 4) {
        const unsigned rowbytes = width << wide;
        unsigned pitch = rowbytes + 4, length = (height - 1) * pitch + rowbytes;
        unsigned origin = reverse ? (height - 1) * pitch : 0;
        int stride = reverse ? -(int)pitch : (int)pitch;
        uint8_t plane[700], flat[650], expected[16], digest[16], swap[130], workspace[88];
        memset(plane, 0xa9, sizeof(plane));
        for (unsigned y = 0; y < height; y++)
            for (unsigned x = 0; x < width; x++) {
                uint16_t pixel = (x * 1151 + y * 71 - width * height) & 4095;
                uint8_t *p = plane + (int)origin + y*(ptrdiff_t)stride + (x << wide);
                unsigned i = y*rowbytes + (x << wide);
                if (wide) {
                    p[big ? 1 : 0] = flat[i] = pixel;
                    p[big ? 0 : 1] = flat[i+1] = pixel >> 8;
                } else {
                    p[0] = flat[i] = pixel;
                }
            }
        av_md5_sum(expected, flat, height*rowbytes);
        for (int bad = 0; bad < 2; bad++) {
            uint64_t matched;
            expected[7] ^= bad;
            bool ok = vive_hevc_hash_plane(plane,length,expected,16,workspace,sizeof(workspace),
                              swap,wide && big ? rowbytes : 0,digest,sizeof(digest),origin,
                              (int64_t)stride,width,height,wide,big,&matched);
            expected[7] ^= bad;
            if (!ok || matched != !bad || memcmp(digest,expected,sizeof(digest))) {
                fprintf(stderr,"hash depth %u big %u reverse %u dimensions %ux%u bad %d\n",
                        wide,big,reverse,width,height,bad);
                return 1;
            }
            checks++;
        }
    }
    printf("%u padded plane hashes and deliberately wrong digests matched the FFmpeg MD5 oracle\n", checks);
    return 0;
}
