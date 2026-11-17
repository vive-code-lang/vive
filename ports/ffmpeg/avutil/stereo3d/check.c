/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavutil/mem.h"
#include "libavutil/stereo3d.h"

static void names(const char *(*name)(unsigned), int (*from)(const char *), int count)
{
    for (int i = 0; i <= count; i++) {
        unsigned id = i == count ? UINT_MAX : i;
        const char *label = name(id);
        printf("%u %s %d %d\n", id, label, from(label), name(id) == label);
        char text[80];
        for (size_t n = 0; n <= strlen(label); n++) {
            memcpy(text, label, n); text[n] = 0;
            printf(" %d", from(text));
            text[n] = '!'; text[n+1] = 0;
            printf(" %d", from(text));
        }
        putchar('\n');
    }
}

static void record(const AVStereo3D *s)
{
    const uint8_t *p = (const uint8_t *)s;
    for (size_t i = 0; i < sizeof(*s); i++) printf("%02x", p[i]);
    putchar('\n');
}

int main(void)
{
    names(av_stereo3d_type_name, av_stereo3d_from_name, 10);
    names(av_stereo3d_view_name, av_stereo3d_view_from_name, 5);
    names(av_stereo3d_primary_eye_name, av_stereo3d_primary_eye_from_name, 4);
    printf("aliases %d %d %d\n", av_stereo3d_view_name(1) == av_stereo3d_primary_eye_name(1),
           av_stereo3d_type_name(8) == av_stereo3d_view_name(3),
           av_stereo3d_type_name(UINT_MAX) == av_stereo3d_primary_eye_name(UINT_MAX));
    AVFrame *f = av_frame_alloc();
    size_t size = 0xbabe;
    AVStereo3D *a = av_stereo3d_alloc_size(&size);
    printf("size %zu\n", size); record(a); av_free(a);
    a = av_stereo3d_alloc(); record(a); av_free(a);
    a = av_stereo3d_create_side_data(f);
    printf("attached %d %d\n", f->nb_side_data, (void *)a == f->side_data[0]->data);
    record(a);
    size = 0xbabe;
    av_max_alloc(0);
    a = av_stereo3d_alloc_size(&size);
    AVStereo3D *b = av_stereo3d_create_side_data(f);
    av_max_alloc(SIZE_MAX);
    printf("refused %d %d %zu %d\n", !a, !b, size, f->nb_side_data);
    av_frame_free(&f);
    return 0;
}
