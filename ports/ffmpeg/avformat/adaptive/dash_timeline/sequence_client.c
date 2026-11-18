/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <inttypes.h>
#include <stdio.h>
#define ff_dash_demuxer dash_sequence_test_demuxer
#include "libavformat/dashdec.c"

int main(void)
{
    struct timeline rows[] = {
        { .starttime = 17, .duration = 7, .repeat = 2 },
        { .starttime = 0,  .duration = 5, .repeat = 3 },
        { .starttime = 91, .duration = 9, .repeat = 1 }
    };
    struct timeline *ptrs[] = { &rows[0], &rows[1], &rows[2] };
    struct representation r = { .timelines = ptrs, .first_seq_no = 4, .fragment_timescale = 1 };
    DASHContext c = { .period_duration = 540, .media_presentation_duration = 40,
                      .publish_time = 300, .suggested_presentation_delay = 13,
                      .time_shift_buffer_depth = 18 };
    AVFormatContext *s = avformat_alloc_context();
    if (!s)
        return 1;
    s->priv_data = &c;
    av_log_set_level(AV_LOG_QUIET);
    for (int repeat = -1; repeat < 5; repeat++) {
        rows[2].repeat = repeat;
        for (int count = 0; count < 4; count++) {
            r.n_timelines = count;
            for (int i = -2; i <= 110; i++)
                printf("walk %"PRId64" %"PRId64"\n",
                       get_segment_start_time_based_on_timeline(&r, i),
                       calc_next_seg_no_from_timelines(&r, i));
            for (int live = 0; live < 2; live++) {
                c.is_live = live;
                for (int has_frags = 0; has_frags < 2; has_frags++) {
                    r.n_fragments = has_frags ? 6 : 0;
                    for (int buffer = 0; buffer < 2; buffer++) {
                        c.min_buffer_time = buffer ? 5 : 0;
                        r.fragment_duration = 6;
                        printf("current %"PRId64"\n", calc_cur_seg_no(s, &r));
                        /* Skip wall-clock-dependent extrema here. The other
                         * loop cases use timeline, fragments or VOD inputs. */
                        if (!live || count || has_frags)
                            printf("max %"PRId64"\n", calc_max_seg_no(&r, &c));
                        r.fragment_duration = 0;
                        printf("min %"PRId64"\n", calc_min_seg_no(s, &r));
                    }
                }
            }
        }
    }
    s->priv_data = NULL;
    avformat_free_context(s);
    return 0;
}
