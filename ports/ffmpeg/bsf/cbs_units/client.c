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
#include "libavutil/opt.h"

typedef struct Input { uint8_t *data; size_t size; } Input;
typedef struct Counts { int payload, opaque; } Counts;

static Input read_file(const char *name)
{
    Input input = { 0 };
    if (!strcmp(name, "-"))
        return input;
    FILE *fp = fopen(name, "rb");
    assert(fp && !fseek(fp, 0, SEEK_END));
    long n = ftell(fp);
    assert(n >= 0 && !fseek(fp, 0, SEEK_SET));
    input.size = n;
    input.data = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(input.data && fread(input.data, 1, n, fp) == (size_t)n);
    fclose(fp);
    return input;
}

static void free_counted(void *opaque, uint8_t *data)
{
    ++*(int *)opaque;
    av_free(data);
}

static void log_message(void *object, int level, const char *fmt, va_list ap)
{
    if (level <= AV_LOG_INFO) {
        printf("log %d ", level);
        vprintf(fmt, ap);
    }
}

static void bytes(const char *kind, const uint8_t *data, size_t n)
{
    printf("%s %zu ", kind, n);
    for (size_t i = 0; i < n; i++)
        printf("%02x", data[i]);
    putchar('\n');
}

static void run_packet(AVBSFContext *bsf, const char *name, const char *side,
                       AVPacket *p, Counts *counts, int index)
{
    Input input = read_file(name);
    uintptr_t source = (uintptr_t)input.data;
    int err;
    if (!input.data)
        return;
    p->buf = av_buffer_create(input.data, input.size, free_counted, &counts->payload, 0);
    assert(p->buf);
    p->data = input.data;
    p->size = input.size;
    p->pts = index % 2 ? AV_NOPTS_VALUE : INT64_MIN + 12;
    p->dts = index % 2 ? INT64_MAX - 5 : AV_NOPTS_VALUE;
    p->duration = index % 2 ? -7 : 789;
    p->pos = 3421 + index;
    p->flags = index % 2 ? 0 : AV_PKT_FLAG_KEY | AV_PKT_FLAG_CORRUPT;
    p->stream_index = 4;
    p->opaque = counts;
    p->opaque_ref = av_buffer_create(av_mallocz(1), 1, free_counted, &counts->opaque, 0);
    assert(p->opaque_ref);
    uint8_t *meta = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 3);
    assert(meta);
    memcpy(meta, "k\0v", 3);
    Input extra = read_file(side);
    if (extra.data)
        assert(av_packet_add_side_data(p, AV_PKT_DATA_NEW_EXTRADATA, extra.data, extra.size) == 0);
    err = av_bsf_send_packet(bsf, p);
    printf("send %d vacant=%d frees=%d,%d\n", err, !p->data && !p->opaque_ref,
           counts->payload, counts->opaque);
    assert(err == 0);
    err = av_bsf_receive_packet(bsf, p);
    printf("receive %d vacant=%d frees=%d,%d\n", err, !p->data && !p->opaque_ref,
           counts->payload, counts->opaque);
    if (err == 0) {
        printf("metadata %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d kept=%d,%d source=%d\n",
               p->pts, p->dts, p->duration, p->pos, p->flags, p->stream_index,
               p->opaque == counts, !!p->opaque_ref, (uintptr_t)p->data == source);
        bytes("packet", p->data, p->size);
        for (int i = 0; i < p->side_data_elems; i++) {
            printf("side %d ", p->side_data[i].type);
            bytes("data", p->side_data[i].data, p->side_data[i].size);
        }
    }
    av_packet_unref(p);
    printf("empty %d frees=%d,%d\n", av_bsf_receive_packet(bsf, p),
           counts->payload, counts->opaque);
}

int main(int argc, char **argv)
{
    assert(argc == 11);
    const AVBitStreamFilter *filter = av_bsf_get_by_name(argv[1]);
    AVBSFContext *bsf = NULL;
    AVPacket *pkt = av_packet_alloc();
    Counts counts = { 0 };
    assert(filter && pkt && av_bsf_alloc(filter, &bsf) == 0);
    const AVCodecDescriptor *codec = avcodec_descriptor_get_by_name(argv[2]);
    assert(codec);
    av_log_set_callback(log_message);
    bsf->par_in->codec_id = codec->id;
    bsf->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    bsf->time_base_in = (AVRational){ 1, 1000 };
    const char *keys[] = { "pass_types", "remove_types", "discard", "discard_flags" };
    for (int i = 0; i < 4; i++)
        if (strcmp(argv[3+i], "-"))
            assert(av_opt_set(bsf->priv_data, keys[i], argv[3+i], 0) >= 0);
    Input extra = read_file(argv[7]);
    bsf->par_in->extradata = extra.data;
    bsf->par_in->extradata_size = extra.size;
    int err = av_bsf_init(bsf);
    printf("init %d\n", err);
    if (err == 0) {
        bytes("output-extradata", bsf->par_out->extradata, bsf->par_out->extradata_size);
        printf("initial %d\n", av_bsf_receive_packet(bsf, pkt));
        run_packet(bsf, argv[8], argv[9], pkt, &counts, 0);
        run_packet(bsf, argv[10], "-", pkt, &counts, 1);
        err = av_bsf_send_packet(bsf, NULL);
        printf("drain %d ", err);
        printf("%d\n", av_bsf_receive_packet(bsf, pkt));
        av_bsf_flush(bsf);
        run_packet(bsf, argv[10], "-", pkt, &counts, 2);
    }
    av_bsf_free(&bsf);
    av_packet_free(&pkt);
    printf("closed frees=%d,%d\n", counts.payload, counts.opaque);
    return 0;
}
