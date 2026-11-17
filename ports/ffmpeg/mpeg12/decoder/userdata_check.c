/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mpeg12dec.c"

static void log_event(void *context, int level, const char *fmt, va_list args)
{
    fwrite(&level, sizeof(level), 1, stdout);
    vfprintf(stdout, fmt, args);
}

static void sample(uint8_t *p, int variant, int k)
{
    switch (variant) {
    case 0:
        memcpy(p, "GA94", 4);
        p[4] = 3; p[5] = (k & 256 ? 0 : 64) | (k % 32);
        break;
    case 1:
        p[0] = 3; p[1] = 1 | (k & 128); p[2] = (k % 32) << 3;
        break;
    case 2:
        memcpy(p, "CC\001\370", 4); p[4] = k & 128;
        for (int i = 5; i + 6 <= 136; i += 6) {
            p[i] = 254 + ((i + k) & 1); p[i + 3] = 254 + ((i + k / 3) & 1);
        }
        if (k & 32) p[5 + 6 * (k % 18)] = 253;
        break;
    case 3: {
        p[0] = 5; p[1] = 2;
        int pos = k & 1 ? 7 : 14;
        p[7] = 5; p[pos] = k % 3 ? 2 : 4;
        p[pos + 2] = k & 63; p[pos + 4] = k & 16 ? 4 : 0;
        break;
    }
    case 4:
        memcpy(p, "DTG1", 4); p[4] = ((k % 4) << 6) | 5;
        break;
    case 5: {
        static const uint8_t modes[] = { 3, 4, 8, 35, 5, 0 };
        memcpy(p, "JP3D", 4); p[4] = 3; p[5] = modes[k % 6] | (k & 128);
        break;
    }
    case 6:
        memcpy(p + (k % 22), "\0TMPGEXS\0", 9);
        break;
    }
}

int main(void)
{
    uint32_t rng = 19711;
    AVCodecContext *av = avcodec_alloc_context3(NULL);
    Mpeg1Context *s = av_mallocz(sizeof(*s));
    av->priv_data = s;
    s->slice.c.avctx = av;
    av_log_set_callback(log_event);
    av_log_set_level(AV_LOG_DEBUG);
    int recognized = 0, rejected = 0, appended = 0;
    for (int k = 0; k < 1280; k++) {
        uint8_t data[160 + AV_INPUT_BUFFER_PADDING_SIZE];
        for (int i = 0; i < 160; i++) {
            rng = rng * 1664525 + 1013904223u;
            data[i] = rng >> 24;
        }
        sample(data, k % 8, k / 8);
        int size = k % 7 ? (k * 17) % 160 : k % 18;
        memset(data + size, 0, sizeof(data) - size);
        int old = k % 11 == 4 ? 5997 : k % 19 == 8 ? 5971 : k % 11;
        if (old) {
            s->a53_buf_ref = av_buffer_alloc(old);
            memset(s->a53_buf_ref->data, 0x91, old);
        }
        s->cc_format = (k / 3) % 10 < 5 ? CC_FORMAT_AUTO : (k / 17) % 5;
        s->slice.c.top_field_first = (k / 7) % 2;
        s->has_afd = s->has_stereo3d = s->tmpgexs = 0;
        s->afd = 255; s->stereo3d_type = AV_STEREO3D_2D;
        if (k % 29 == 9)
            av_max_alloc(1);
        int ret = mpeg_decode_a53_cc(av, data, size);
        mpeg_decode_user_data(av, data, size);
        av_max_alloc(SIZE_MAX);
        int total = s->a53_buf_ref ? s->a53_buf_ref->size : 0;
        int row[] = { ret, s->cc_format, old, total, s->has_afd, s->afd,
                      s->has_stereo3d, s->stereo3d_type, s->tmpgexs };
        fwrite(row, sizeof(row), 1, stdout);
        if (total > old)
            fwrite(s->a53_buf_ref->data + old, total - old, 1, stdout);
        recognized += ret > 0; rejected += ret < 0; appended += total - old;
        av_buffer_unref(&s->a53_buf_ref);
    }
    av->priv_data = NULL;
    av_free(s); avcodec_free_context(&av);
    fprintf(stderr, "%d caption records recognized, %d refused, %d appended bytes\n", recognized, rejected, appended);
    return !(recognized && rejected && appended);
}
