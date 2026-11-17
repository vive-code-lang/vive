/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Test-only observation inside the fixed/float decoder's actual translation unit. */
#include <stdio.h>

static void history_observe(MPADecodeContext *s, int event, int a, int b, int c)
{
    static FILE *out;
    if (!out) {
        out = fopen(getenv("VIVE_MPA_HISTORY_TRACE"), "ab");
        av_assert0(out);
    }
    int pending = s->in_gb.buffer != NULL, saved = 0, planes = 0;
    if (event == 'F')
        saved = s->last_buf_size;
    if (event == 'B' && s->gb.buffer == s->last_buf)
        saved = s->gb.size_in_bits / 8;
    if (event == 'B' && a)
        planes = s->nb_channels * (sizeof(s->mdct_buf[0]) + a * 18 * 32 * sizeof(INTFLOAT));
    const int32_t row[] = {
        event, USE_FLOATS, s->nb_channels, s->gb.buffer == s->last_buf,
        get_bits_count(&s->gb), s->gb.size_in_bits, pending,
        pending ? get_bits_count(&s->in_gb) : 0, pending ? s->in_gb.size_in_bits : 0,
        s->last_buf_size, s->extrasize, a, b, c, saved + planes,
    };
    av_assert0(fwrite(row, 1, sizeof(row), out) == sizeof(row));
    av_assert0(fwrite(s->last_buf, 1, saved, out) == saved);
    if (planes) {
        for (int ch = 0; ch < s->nb_channels; ++ch) {
            size_t bytes = a * 18 * 32 * sizeof(INTFLOAT);
            av_assert0(fwrite(s->mdct_buf[ch], 1, sizeof(s->mdct_buf[ch]), out) == sizeof(s->mdct_buf[ch]));
            av_assert0(fwrite(s->sb_samples[ch], 1, bytes, out) == bytes);
        }
    }
}

/* Exercise the suffix repair boundaries with the actual padded packet, native
   reader configuration, and codec history. The ordinary media runs leave
   VIVE_MPA_HISTORY_REPAIR unset. */
static void history_inject(MPADecodeContext *s, const uint8_t *packet, int bytes, int *frames)
{
    static int done;
    const char *setting = getenv("VIVE_MPA_HISTORY_REPAIR");
    if (!setting || done)
        return;
    int kind = atoi(setting);
    if (kind == 4 && bytes <= 512)
        return;
    done = 1;
    init_get_bits8(&s->gb, packet, bytes);
    s->in_gb.buffer = NULL;
    s->extrasize = 0;
    if (kind < 3) {
        skip_bits_long(&s->gb, 11);
        s->in_gb = s->gb;
        int old_bytes = kind == 0 ? 64 : kind == 1 ? 513 : 521;
        init_get_bits8(&s->gb, s->last_buf, old_bytes);
        skip_bits_long(&s->gb, kind == 0 ? 8*(old_bytes+1) : kind == 1 ? 0 : 71);
    } else if (kind == 3) {
        skip_bits_long(&s->gb, 8*(bytes+1));
    } else if (kind == 5) {
        skip_bits_long(&s->gb, 8*(bytes-1));
        *frames = AVERROR_INVALIDDATA;
    }
    history_observe(s, 'I', kind, bytes, *frames);
}
