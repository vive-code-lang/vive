/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavformat/avformat.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/mathematics.h"
#include "libavutil/mem.h"
#include "chapter_impl.h"

static unsigned observations;

static void exercise(int n, int shape, int timing, int refuse)
{
    enum { CAPACITY = 65 };
    AVChapter chapters[CAPACITY] = {0}, *positions[CAPACITY];
    const AVRational bases[] = {{1,1000},{1,90000},{1001,30000},{3,1000},{1,1}};
    const int64_t times[][2] = {{0,AV_NOPTS_VALUE},{1500000,AV_NOPTS_VALUE},{-9,0},
        {1500000,-3000000},{10,INT64_MAX-10},{10,INT64_MAX-11},{500000,-500000},{3000007,465001}};
    AVFormatContext s = {.chapters=positions,.nb_chapters=n,.duration=times[timing][0],.start_time=times[timing][1]};
    uint32_t seed = 7221 + 101 * shape;
    for (int i = 0; i < n; i++) {
        AVChapter *ch = &chapters[i];
        ch->id = i & 1 ? -(int64_t)i : i + 21;
        if (i == 0) ch->id = INT64_MIN;
        else if (i == n - 1) ch->id = INT64_MAX;
        ch->time_base = shape == 2 || shape == 3 || shape == 4 ? bases[i % 5] : bases[0];
        switch (shape) {
        case 2: /* Distinct times in five clocks; some rescale to the current tick. */
            ch->start = (int64_t)(i/3) * ch->time_base.den / ch->time_base.num + i%3;
            break;
        case 3: /* Equal starts in different time bases resolve by signed ID. */
            ch->start = (int64_t)(i%5) * 3003 * ch->time_base.den / ch->time_base.num;
            break;
        case 4: /* A missing start can precede an ordinary time in a finer or coarser clock. */
            ch->start = i == n/2 ? AV_NOPTS_VALUE : (int64_t)(i-7) * ch->time_base.den / ch->time_base.num;
            break;
        case 5: ch->start = i%4 ? -1500 + i * 53 : AV_NOPTS_VALUE; break;
        case 6: ch->start = i & 1 ? INT64_MAX - i : INT64_MIN + i; break;
        default: ch->start = i * 173 - 49;
        }
        ch->end = (i + timing) % 7 == 3 ? -700 - i : AV_NOPTS_VALUE;
        ch->metadata = (AVDictionary *)(uintptr_t)(i+1);
        positions[i] = ch;
    }
    if (shape == 1) {
        for (int i=0;i<n/2;i++) FFSWAP(AVChapter *, positions[i], positions[n-1-i]);
    } else if (shape >= 2) {
        for (int i=n-1;i>0;i--) {
            seed = seed * 1664525 + 1013904223;
            FFSWAP(AVChapter *, positions[i], positions[seed%(i+1)]);
        }
    }
    if (refuse)
        av_max_alloc(n ? n * sizeof(*positions) - 1 : 0);
    int rc = compute_chapters_end(&s);
    if (refuse)
        av_max_alloc(INT_MAX);
    if (rc != (refuse && n ? AVERROR(ENOMEM) : 0)) abort();
    printf("%u n=%d shape=%d mode=%d oom=%d rc=%d", ++observations,n,shape,timing,refuse,rc);
    for (int j=0; j<n; j++) {
        const AVChapter *ch=positions[j];
        printf(" %td/%"PRId64"/%"PRId64"/%"PRId64"/%d/%d/%"PRIuPTR,
               ch-chapters,ch->id,ch->start,ch->end,ch->time_base.num,ch->time_base.den,(uintptr_t)ch->metadata);
    }
    putchar('\n');
}

int main(void)
{
    int sizes[]={0,1,2,9,16,17,33,65};
    for (int i=0;i<FF_ARRAY_ELEMS(sizes);i++) {
        for (int shape=0;shape<7;shape++)
            for (int mode=0;mode<8;mode++) exercise(sizes[i],shape,mode,0);
        exercise(sizes[i],3,1,1);
    }
    return ferror(stdout) != 0;
}
