/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_windows.h>

#if USE_FIXED
#define WINDOW_ABI(name) ff_aac_fixed_window_ ## name
#define VIVE_WINDOW vive_aac_window_fixed
#else
#define WINDOW_ABI(name) ff_aac_float_window_ ## name
#define VIVE_WINDOW vive_aac_window_float
#endif

typedef struct AAC_RENAME(WindowJob) {
    AACDecContext *ac;
    av_tx_fn run[2];
    AVTXContext *mdct[2];
    const INTFLOAT *window[3];
} AAC_RENAME(WindowJob);

bool WINDOW_ABI(transform)(uint64_t ref, uint8_t *dst, size_t dst_size, const uint8_t *src,
                           size_t src_size, uint64_t small)
{
    AAC_RENAME(WindowJob) *j = (void *)(uintptr_t)ref;
    j->run[small](j->mdct[small], dst, (void *)src, sizeof(INTFLOAT));
    return true;
}

bool WINDOW_ABI(mix)(uint64_t ref, uint8_t *dst, size_t dst_size,
                     const uint8_t *left, size_t left_size, const uint8_t *right, size_t right_size,
                     uint64_t window, uint64_t half)
{
    AAC_RENAME(WindowJob) *j = (void *)(uintptr_t)ref;
    j->ac->fdsp->vector_fmul_window((INTFLOAT *)dst, (const INTFLOAT *)left, (const INTFLOAT *)right,
                                    j->window[window], half);
    return true;
}

static void AAC_RENAME(decode_window)(AAC_RENAME(WindowJob) *job, SingleChannelElement *sce,
                                      unsigned n, int low_delay)
{
    AACDecContext *ac = job->ac;
    VIVE_WINDOW((uintptr_t)job, (const uint8_t *)sce->AAC_RENAME(coeffs), sizeof(sce->AAC_RENAME(coeffs)),
                (uint8_t *)sce->AAC_RENAME(output), n * sizeof(INTFLOAT),
                (uint8_t *)sce->AAC_RENAME(saved), sizeof(sce->AAC_RENAME(saved)),
                (uint8_t *)ac->AAC_RENAME(buf_mdct), sizeof(ac->AAC_RENAME(buf_mdct)),
                (uint8_t *)ac->AAC_RENAME(temp), sizeof(ac->AAC_RENAME(temp)), n,
                sce->ics.window_sequence[0], sce->ics.window_sequence[1], low_delay, sce->ics.use_kb_window[1]);
}

/* FFmpeg chooses each IMDCT and multiply-window implementation for the installed CPU. */
#define AAC_WINDOW(function, N, S, TABLE) \
static void AAC_RENAME(function)(AACDecContext *ac, SingleChannelElement *sce) \
{ \
    int current = sce->ics.use_kb_window[0], previous = sce->ics.use_kb_window[1]; \
    AAC_RENAME(WindowJob) job = { \
        .ac = ac, .run = { ac->mdct ## N ## _fn, ac->mdct ## S ## _fn }, \
        .mdct = { ac->mdct ## N, ac->mdct ## S }, \
        .window = { previous ? TABLE(aac_kbd_long_ ## N) : TABLE(sine_ ## N), \
                    previous ? TABLE(aac_kbd_short_ ## S) : TABLE(sine_ ## S), \
                    current ? TABLE(aac_kbd_short_ ## S) : TABLE(sine_ ## S) } \
    }; \
    AAC_RENAME(decode_window)(&job, sce, N, 0); \
}

AAC_WINDOW(imdct_and_windowing,     1024, 128, AAC_RENAME2)
AAC_WINDOW(imdct_and_windowing_960,  960, 120, AAC_RENAME)
AAC_WINDOW(imdct_and_windowing_768,  768,  96, AAC_RENAME)
#undef AAC_WINDOW

static void AAC_RENAME(imdct_and_windowing_ld)(AACDecContext *ac, SingleChannelElement *sce)
{
    AAC_RENAME(WindowJob) job = {
        .ac = ac, .run = { ac->mdct512_fn }, .mdct = { ac->mdct512 },
        .window = { AAC_RENAME2(sine_512), AAC_RENAME2(sine_128) }
    };
    AAC_RENAME(decode_window)(&job, sce, 512, 1);
}

#undef WINDOW_ABI
#undef VIVE_WINDOW

static void AAC_RENAME(imdct_and_windowing_eld)(AACDecContext *ac, SingleChannelElement *sce)
{
    const int n = ac->oc[1].m4ac.frame_length_short ? 480 : 512;
    const INTFLOAT *window = n == 480 ? AAC_RENAME(ff_aac_eld_window_480) : AAC_RENAME(ff_aac_eld_window_512);
    AAC_RENAME(WindowJob) job = {
        .ac = ac, .mdct = { n == 480 ? ac->mdct480 : ac->mdct512 },
        .run = { n == 480 ? ac->mdct480_fn : ac->mdct512_fn }
    };
#if USE_FIXED
#define DECODE_ELD vive_aac_eld_fixed
#else
#define DECODE_ELD vive_aac_eld_float
#endif
    DECODE_ELD((uintptr_t)&job, (uint8_t *)sce->AAC_RENAME(coeffs), sizeof(sce->AAC_RENAME(coeffs)),
               (uint8_t *)sce->AAC_RENAME(output), n * sizeof(INTFLOAT),
               (uint8_t *)sce->AAC_RENAME(saved), sizeof(sce->AAC_RENAME(saved)),
               (uint8_t *)ac->AAC_RENAME(buf_mdct), sizeof(ac->AAC_RENAME(buf_mdct)),
               (const uint8_t *)window, 4 * n * sizeof(INTFLOAT), n, HAVE_BIGENDIAN);
#undef DECODE_ELD
}

static void AAC_RENAME(vive_clip_output)(AACDecContext *ac, ChannelElement *che, int type, int samples)
{
#if USE_FIXED
    size_t bytes = samples * sizeof(int32_t);
    vive_aac_clip_output((uint8_t *)che->ch[0].output_fixed, bytes,
                         (uint8_t *)che->ch[1].output_fixed, che->ch[1].output_fixed ? bytes : 0,
                         samples, type, ac->oc[1].m4ac.ps, HAVE_BIGENDIAN);
#endif
}
