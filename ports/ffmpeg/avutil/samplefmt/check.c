/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Public libavutil client. Compare its complete binary transcript between builds. */
#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"

static void number(int value)
{
    fwrite(&value, sizeof(value), 1, stdout);
}

static void formats(void)
{
    static const int sizes[] = { -1, 0, 1, 5, 11, 12, 13, 17 };
    const char *misses[] = { "", "s6", "s16px", "S16", "s24", "fltp!" };
    for (int fmt = -2; fmt <= AV_SAMPLE_FMT_NB + 1; fmt++) {
        const char *name = av_get_sample_fmt_name(fmt);
        if (name) {
            assert(av_get_sample_fmt(name) == fmt);
            assert(av_get_sample_fmt_name(fmt) == name);
            fwrite(name, 1, strlen(name) + 1, stdout);
        } else {
            putchar(0);
        }
        number(av_get_bytes_per_sample(fmt));
        number(av_sample_fmt_is_planar(fmt));
        number(av_get_packed_sample_fmt(fmt));
        number(av_get_planar_sample_fmt(fmt));
        for (int desired = -1; desired <= 2; desired++)
            number(av_get_alt_sample_fmt(fmt, desired));
        for (unsigned i = 0; i < sizeof(sizes) / sizeof(*sizes); i++) {
            char text[20];
            memset(text, 0xa5, sizeof(text));
            assert(av_get_sample_fmt_string(text + 1, sizes[i], fmt) == text + 1);
            fwrite(text, 1, sizeof(text), stdout);
        }
    }
    for (unsigned i = 0; i < sizeof(misses) / sizeof(*misses); i++)
        number(av_get_sample_fmt(misses[i]));
}

static void layouts(void)
{
    static const int counts[] = { 0, 1, 17, 32, 33, INT_MAX - 31, INT_MAX };
    static const int alignments[] = { -1, 0, 1, 3, 8, 256, INT_MAX };
    for (int fmt = -1; fmt <= AV_SAMPLE_FMT_NB; fmt++)
        for (int channels = 0; channels <= 3; channels++)
            for (unsigned n = 0; n < sizeof(counts) / sizeof(*counts); n++)
                for (unsigned a = 0; a < sizeof(alignments) / sizeof(*alignments); a++) {
                    int line = -71;
                    int size = av_samples_get_buffer_size(&line, channels, counts[n], fmt, alignments[a]);
                    number(size);
                    number(line);
                    if (size >= 0 && size < 4096) {
                        uint8_t buffer[4096];
                        for (int use_buffer = 0; use_buffer < 2; use_buffer++) {
                            uint8_t *slots[4] = { buffer, buffer, buffer, buffer };
                            int stride = -72;
                            assert(av_samples_fill_arrays(slots, &stride, use_buffer ? buffer : NULL,
                                                          channels, counts[n], fmt, alignments[a]) == size);
                            assert(line == stride);
                            for (unsigned i = 0; i < 4; i++)
                                number(slots[i] ? (int)(slots[i] - buffer) : -1);
                        }
                    }
                }
}

static void samples(void)
{
    for (int fmt = 0; fmt < AV_SAMPLE_FMT_NB; fmt++) {
        int line, channels = 3, count = 39;
        int planes = av_sample_fmt_is_planar(fmt) ? channels : 1;
        int active = count * av_get_bytes_per_sample(fmt) * channels / planes;
        uint8_t **data, **other;
        int size = av_samples_alloc_array_and_samples(&data, &line, channels, count, fmt, 32);
        assert(size > 0 && av_samples_alloc_array_and_samples(&other, NULL, channels, count, fmt, 32) == size);
        for (int p = 0; p < planes; p++) {
            fwrite(data[p], 1, active, stdout);
            for (int i = 0; i < line; i++) {
                data[p][i] = (uint8_t)(p * 41 + 11 * i);
                other[p][i] = 0x9b;
            }
        }
        /* Exercise both aliases with source and destination offsets in either order. */
        assert(!av_samples_copy(data, data, 5, 1, 21, channels, fmt));
        assert(!av_samples_copy(data, data, 2, 7, 19, channels, fmt));
        uint8_t *interior[3];
        for (int p = 0; p < planes; p++)
            interior[p] = data[p] + 7 * av_get_bytes_per_sample(fmt) * channels / planes;
        assert(!av_samples_copy(interior, interior, -3, -6, 13, channels, fmt));
        assert(!av_samples_copy(other, data, 0, 3, 30, channels, fmt));
        assert(!av_samples_set_silence(data, 5, 17, channels, fmt));
        for (int p = 0; p < planes; p++) {
            fwrite(data[p], 1, line, stdout);
            fwrite(other[p], 1, line, stdout);
        }
        av_freep(&other[0]);
        av_freep(&other);
        av_freep(&data[0]);
        av_freep(&data);
    }
}

static void failures(void)
{
    /* Refuse both the pointer-table allocation and the later sample-block
     * allocation. The API clears the published table in both cases. */
    static const size_t limits[] = { 1, 64 };
    for (unsigned i = 0; i < 2; i++) {
        int line = -73;
        uint8_t **data = (uint8_t **)(uintptr_t)1;
        av_max_alloc(limits[i]);
        number(av_samples_alloc_array_and_samples(&data, &line, 3, 100, AV_SAMPLE_FMT_S32P, 8));
        assert(!data && line == -73);
    }
    av_max_alloc(INT_MAX);
}

int main(void)
{
    formats();
    layouts();
    samples();
    failures();
    return ferror(stdout);
}
