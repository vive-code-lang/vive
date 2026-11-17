/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void logger(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(format, args);
    }
}

static uint8_t *load(const char *path, int *size)
{
    if (!strcmp(path, "-")) {
        *size = 0;
        return NULL;
    }
    FILE *f = fopen(path, "rb");
    assert(f && !fseek(f, 0, SEEK_END));
    *size = ftell(f);
    rewind(f);
    uint8_t *p = av_mallocz(*size + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(p && fread(p, 1, *size, f) == (size_t)*size);
    fclose(f);
    return p;
}

static void dump(const char *label, const uint8_t *p, size_t size)
{
    printf("%s ", label);
    for (size_t i = 0; i < size; i++)
        printf("%02x", p[i]);
    putchar('\n');
}

/* codec, public filter string, initial extradata, packet side extradata, packet files... */
int main(int argc, char **argv)
{
    assert(argc >= 6);
    av_log_set_callback(logger);
    const AVCodecDescriptor *codec = avcodec_descriptor_get_by_name(argv[1]);
    AVBSFContext *bsf = NULL;
    assert(codec && !av_bsf_list_parse_str(argv[2], &bsf));
    bsf->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    bsf->par_in->codec_id = codec->id;
    bsf->time_base_in = (AVRational){1, 90000};
    bsf->par_in->extradata = load(argv[3], &bsf->par_in->extradata_size);
    int init = av_bsf_init(bsf);
    printf("init %d\n", init);
    if (init < 0)
        goto done;
    dump("extra", bsf->par_out->extradata, bsf->par_out->extradata_size);
    for (int i = 5; i < argc; i++) {
        int size;
        uint8_t *bytes = load(argv[i], &size);
        AVPacket *p = av_packet_alloc();
        assert(p && !av_packet_from_data(p, bytes, size));
        p->pts = 100 + i; p->dts = -2 - i; p->duration = 3 + i; p->pos = 24 + i;
        p->stream_index = 9; p->time_base = (AVRational){1, 25};
        p->flags = i & 1 ? AV_PKT_FLAG_KEY : AV_PKT_FLAG_DISCARD;
        p->opaque = &argc;
        p->opaque_ref = av_buffer_alloc(1);
        assert(p->opaque_ref);
        p->opaque_ref->data[0] = 12 + i;
        uint8_t *tag = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 3);
        assert(tag);
        tag[0] = 7; tag[1] = i; tag[2] = 255;
        if (i == 5 && strcmp(argv[4], "-")) {
            uint8_t *side = load(argv[4], &size);
            assert(!av_packet_add_side_data(p, AV_PKT_DATA_NEW_EXTRADATA, side, size));
        }
        assert(!av_bsf_send_packet(bsf, p) && !p->data && !p->opaque_ref);
        int ret = av_bsf_receive_packet(bsf, p);
        printf("receive %d\n", ret);
        if (!ret) {
            assert(p->pts == 100 + i && p->dts == -2 - i && p->duration == 3 + i &&
                   p->pos == 24 + i && p->stream_index == 9 && p->time_base.num == 1 &&
                   p->time_base.den == 25 && p->flags == (i & 1 ? AV_PKT_FLAG_KEY : AV_PKT_FLAG_DISCARD));
            assert(p->opaque == &argc && p->opaque_ref && p->opaque_ref->data[0] == 12 + i);
            size_t tag_size;
            const uint8_t *preserved = av_packet_get_side_data(p, AV_PKT_DATA_STRINGS_METADATA, &tag_size);
            assert(preserved && tag_size == 3 && preserved[0] == 7 && preserved[1] == i && preserved[2] == 255);
            dump("packet", p->data, p->size);
            for (int j = 0; j < p->side_data_elems; j++) {
                AVPacketSideData *s = &p->side_data[j];
                printf("side-%d ", s->type);
                dump("bytes", s->data, s->size);
            }
            av_packet_unref(p);
        } else {
            assert(!p->buf && !p->size && !p->side_data_elems);
        }
        assert(av_bsf_receive_packet(bsf, p) == AVERROR(EAGAIN));
        av_packet_free(&p);
    }
    AVPacket *tail = av_packet_alloc();
    assert(!av_bsf_send_packet(bsf, NULL));
    assert(av_bsf_receive_packet(bsf, tail) == AVERROR_EOF);
    av_packet_free(&tail);
done:
    av_bsf_free(&bsf);
    return 0;
}
