/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* A public FFmpeg client. Compare the complete transcript from each build. */
#include <ctype.h>
#include <limits.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavutil/pixdesc.h"

static void describe(void)
{
    const AVPixFmtDescriptor *next = NULL;
    for (int id = -1; id <= AV_PIX_FMT_NB; id++) {
        const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(id);
        int x = -9, y = 17, alias = 42;
        const char *name = av_get_pix_fmt_name(id);
        int status = av_pix_fmt_get_chroma_sub_sample(id, &x, &y);
        av_pix_fmt_get_chroma_sub_sample(id, &alias, &alias);
        printf("format %d %s %d %d %d %d %d %d\n", id, name ? name : "-",
               status, x, y, alias, av_pix_fmt_count_planes(id), av_pix_fmt_swap_endianness(id));
        if (id == AV_PIX_FMT_NB) continue;
        for (int n = -1; n < 42; n++) {
            char buf[48];
            memset(buf, 0xa5, sizeof(buf));
            char *p = av_get_pix_fmt_string(buf + 1, n, id);
            printf("display %d %d %d ", id, n, p == buf + 1);
            fwrite(buf, 1, sizeof(buf), stdout);
            putchar('\n');
        }
        if (!d) continue;
        next = av_pix_fmt_desc_next(next);
        printf("desc %d %d %d %d %d %llu %s %d %d\n", next == d, av_pix_fmt_desc_get_id(d),
               d->nb_components, d->log2_chroma_w, d->log2_chroma_h,
               (unsigned long long)d->flags, d->alias ? d->alias : "-",
               av_get_bits_per_pixel(d), av_get_padded_bits_per_pixel(d));
        for (unsigned c = 0; c < 4; c++)
            printf("comp %d %d %d %d %d\n", d->comp[c].plane, d->comp[c].step,
                   d->comp[c].offset, d->comp[c].shift, d->comp[c].depth);
        const char *spellings[] = {d->name, d->alias};
        for (unsigned k = 0; k < 2; k++) {
            const char *s = spellings[k];
            if (!s) continue;
            char text[96];
            size_t size = strlen(s);
            for (size_t n = 0; n <= size; n++) {
                memcpy(text, s, n);
                text[n] = 0;
                int original = av_get_pix_fmt(text);
                for (size_t j = 0; j < n; j++) text[j] = toupper((unsigned char)text[j]);
                printf("lookup %d %d\n", original, av_get_pix_fmt(text));
            }
        }
    }
    printf("end %d %d\n", av_pix_fmt_desc_next(next) == NULL, av_pix_fmt_desc_get_id(NULL));
    static const char *extra[] = {"rgb32", "bgr32", "gray8,y8", "Y8", "Y8A", "gray",
        "xfake", "gray16", "z", "0123456789012345678901234567890le", "y16", "Y16", "Y8", "gray8,y8x"};
    for (unsigned i = 0; i < sizeof(extra) / sizeof(*extra); i++)
        printf("extra %s %d\n", extra[i], av_get_pix_fmt(extra[i]));
}

static void labels(void)
{
#define FAMILY(group) do { \
    for (int i = -1; i <= 258; i++) { \
        const char *s = av_##group##_name(i); \
        if (!s) { printf(#group " %d -\n", i); continue; } \
        char extended[80], upper[80]; \
        snprintf(extended, sizeof(extended), "%s_suffix", s); \
        for (size_t j = 0; j <= strlen(s); j++) upper[j] = toupper((unsigned char)s[j]); \
        printf(#group " %d %s %d %d %d\n", i, s, av_##group##_from_name(s), \
               av_##group##_from_name(extended), av_##group##_from_name(upper)); \
    } \
} while (0)
    FAMILY(color_range); FAMILY(color_primaries); FAMILY(color_transfer);
    FAMILY(color_space); FAMILY(chroma_location); FAMILY(alpha_mode);
#undef FAMILY
    for (int i = -2; i <= AVCHROMA_LOC_NB + 1; i++) {
        int x = -44, y = -33, both = 71;
        int rc = av_chroma_location_enum_to_pos(&x, &y, i);
        av_chroma_location_enum_to_pos(&both, &both, i);
        printf("location %d %d %d %d %d\n", i, rc, x, y, both);
    }
    for (int x = -64; x <= 256; x += 32)
        for (int y = -64; y <= 320; y += 32)
            printf("coordinates %d %d %d\n", x, y, av_chroma_location_pos_to_enum(x, y));
}

static void custom_geometry(void)
{
    for (unsigned i = 0; i < 120; i++) {
        AVPixFmtDescriptor d = { .nb_components = i % 5, .log2_chroma_w = i % 3,
            .log2_chroma_h = i / 2 % 3, .flags = i & 1 ? AV_PIX_FMT_FLAG_BITSTREAM : 0 };
        for (int j = 0; j < 4; j++)
            d.comp[j] = (AVComponentDescriptor){ (i + j * (i % 4)) % 4,
                1 + ((i * 71 + j) % 800), -1, 3, 1 + (i * 61 + j) % 600 };
        printf("custom %u %d %d\n", i, av_get_bits_per_pixel(&d), av_get_padded_bits_per_pixel(&d));
    }
}

/* Exercise every directed source/destination pair, using different alternatives
 * and pre-existing loss masks. Store integers directly to keep the transcript small. */
static void negotiate(void)
{
    static const int masks[] = {0, FF_LOSS_ALPHA, FF_LOSS_DEPTH, FF_LOSS_COLORSPACE,
        FF_LOSS_RESOLUTION | FF_LOSS_EXCESS_RESOLUTION, FF_LOSS_EXCESS_DEPTH, 255, -1};
    for (int s = -1; s <= AV_PIX_FMT_NB; s++) {
        for (int d = -1; d <= AV_PIX_FMT_NB; d++) {
            int out[14], n = 0;
            for (int alpha = 0; alpha < 2; alpha++) {
                out[n++] = av_get_pix_fmt_loss(d, s, alpha);
                int rival = (s * 17 + d * 71 + 681 + 29 * alpha) % (AV_PIX_FMT_NB + 2) - 1;
                out[n++] = av_find_best_pix_fmt_of_2(d, rival, s, alpha, NULL);
                int loss = 0;
                out[n++] = av_find_best_pix_fmt_of_2(d, rival, s, alpha, &loss);
                out[n++] = loss;
                loss = masks[((s + 1) * 5 + d + 1 + alpha) % 8];
                out[n++] = av_find_best_pix_fmt_of_2(rival, d, s, alpha, &loss);
                out[n++] = loss;
            }
            fwrite(out, sizeof(out[0]), n, stdout);
        }
    }
}

int main(void)
{
    describe();
    labels();
    custom_geometry();
    negotiate();
    return 0;
}
