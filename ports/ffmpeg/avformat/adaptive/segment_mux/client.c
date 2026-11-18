/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <inttypes.h>
#include <stdio.h>
#define ff_segment_muxer segment_test_muxer
#define ff_stream_segment_muxer stream_segment_test_muxer
#include "libavformat/segment.c"

int main(void)
{
    const char * const values[] = { "", ",1", "1,,3", "1,", "0", "-3", "+3", " 1,  2", "1:01,2:00",
        "1,1,4", "10,3", "1 ,5", "03,45,237", "2147483647", "1ms,2s,36m", "10,3,,5", "0.25,0.5", "1junk" };
    const char * const names[] = { "s.ts", "x y.ts", "a,\"b\".ts", "first\nsecond", "\rlead" };
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(values); i++) {
        int nf = 0, nt = 0, *frames = NULL;
        int64_t *times = NULL;
        int f = parse_frames(NULL, &frames, &nf, values[i]);
        int t = parse_times(NULL, &times, &nt, values[i]);
        printf("options %d %d %d %d", f, nf, t, nt);
        if (f >= 0)
            for (int j = 0; j < nf; j++)
                printf(" %d", frames[j]);
        if (t >= 0)
            for (int j = 0; j < nt; j++)
                printf(" %"PRId64, times[j]);
        putchar('\n');
        av_free(frames);
        av_free(times);
    }
    for (int type = 0; type < LIST_TYPE_NB; type++)
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(names); i++) {
            SegmentListEntry e = { .filename = (char *)names[i], .start_time = -0.1234567, .end_time = 29.875 };
            AVIOContext *b;
            uint8_t *p;
            if (avio_open_dyn_buf(&b) < 0)
                return 1;
            segment_list_print_entry(b, type, &e, NULL);
            int n = avio_close_dyn_buf(b, &p);
            if (n < 0 || fwrite(p, 1, n, stdout) != (size_t)n)
                return 1;
            av_free(p);
        }
    return 0;
}
