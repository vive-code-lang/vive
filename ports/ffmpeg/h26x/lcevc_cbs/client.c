/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdarg.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_lcevc.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"
#include "libavutil/refstruct.h"

static void diagnostic(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(fmt, args);
    }
}

static int record(int *kind, uint8_t **data)
{
    uint8_t header[5];
    if (fread(header, 1, sizeof(header), stdin) != sizeof(header))
        return -1;
    *kind = header[0];
    unsigned size = AV_RB32(header + 1);
    *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!*data || fread(*data, 1, size, stdin) != size)
        return -2;
    return size;
}

static int wire(void)
{
    CodedBitstreamContext *c = NULL;
    CodedBitstreamFragment frag = {0};
    if (ff_cbs_init(&c, AV_CODEC_ID_LCEVC, NULL) < 0)
        return 1;
    int size, kind;
    uint8_t *data;
    while ((size = record(&kind, &data)) >= 0) {
        if (kind == 2) {
            ff_cbs_flush(c);
            av_free(data);
            continue;
        }
        int status;
        if (kind == 1) {
            AVCodecParameters p = { .codec_type = AVMEDIA_TYPE_VIDEO, .codec_id = AV_CODEC_ID_LCEVC,
                                    .extradata = data, .extradata_size = size };
            status = ff_cbs_read_extradata(c, &frag, &p);
        } else {
            status = ff_cbs_read(c, &frag, NULL, data, size);
        }
        CodedBitstreamLCEVCContext *s = c->priv_data;
        printf("read %d %d %d %d %d %d %d\n", status, frag.nb_units, s->common.mp4,
               s->common.nal_length_size, !!s->sc, !!s->gc, !!s->pc);
        if (status >= 0) {
            for (int i = 0; i < frag.nb_units; ++i) {
                CodedBitstreamUnit *u = &frag.units[i];
                printf("unit %u %zu %d\n", u->type, u->data_size, !!u->content);
                if (u->content && (u->type == 28 || u->type == 29)) {
                    LCEVCRawProcessBlockList *list = &((LCEVCRawNAL *)u->content)->process_block_list;
                    for (int j = 0; j < list->nb_blocks; ++j) {
                        LCEVCRawProcessBlock *block = &list->blocks[j];
                        printf("block %u %u %zu %d\n", block->payload_type, block->payload_size,
                               block->extension_bit_length, !!block->payload_ref);
                        if (block->payload_type == 3) {
                            LCEVCRawEncodedData *slice = block->payload;
                            printf("slice %zu %zu %td %d\n", slice->header_size, slice->data_size,
                                   slice->data - u->data, slice->data_ref->buffer == u->data_ref->buffer);
                        }
                    }
                }
            }
            status = ff_cbs_write_fragment_data(c, &frag);
            printf("write %d %zu\n", status, frag.data_size);
            if (status >= 0)
                fwrite(frag.data, 1, frag.data_size, stdout);
        }
        ff_cbs_fragment_reset(&frag);
        av_free(data);
    }
    ff_cbs_fragment_free(&frag);
    ff_cbs_close(&c);
    return size != -1 || ferror(stdout);
}

static int bsf(const char *options)
{
    char description[512];
    snprintf(description, sizeof(description), "lcevc_metadata%s", options);
    AVBSFContext *c = NULL;
    if (av_bsf_list_parse_str(description, &c) < 0)
        return 1;
    c->par_in->codec_id = AV_CODEC_ID_LCEVC;
    c->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    c->time_base_in = (AVRational){1, 30};
    if (av_bsf_init(c) < 0)
        return 1;
    AVPacket *p = av_packet_alloc();
    int size, kind;
    int64_t stamp = 0;
    uint8_t *data;
    while ((size = record(&kind, &data)) >= 0) {
        if (kind == 2) {
            av_bsf_flush(c);
            av_free(data);
            continue;
        }
        if (av_packet_from_data(p, data, size) < 0)
            return 1;
        p->pts = p->dts = stamp++;
        p->flags |= kind ? AV_PKT_FLAG_KEY : 0;
        int sent = av_bsf_send_packet(c, p);
        printf("send %d\n", sent);
        while (sent >= 0) {
            int ret = av_bsf_receive_packet(c, p);
            printf("packet %d %d %"PRId64"\n", ret, p->size, p->pts);
            if (ret < 0)
                break;
            fwrite(p->data, 1, p->size, stdout);
            av_packet_unref(p);
        }
        av_packet_unref(p);
    }
    av_packet_free(&p);
    av_bsf_free(&c);
    return size != -1 || ferror(stdout);
}

static void released(AVRefStructOpaque opaque, void *data)
{
    ++*(int *)opaque.nc;
}

static int blocks(int fixed)
{
    int marker = 23, destroyed = 0;
    LCEVCRawNAL nal = {0};
    CodedBitstreamUnit unit = { .type = 29, .content = &nal };
    CodedBitstreamFragment frag = { .units = &unit, .nb_units = 1 };
    LCEVCRawProcessBlockList *list = &nal.process_block_list;
    for (int type = 0; type <= 8; ++type) {
        const LCEVCProcessBlockTypeDescriptor *d = ff_cbs_lcevc_process_block_find_type(NULL, type);
        printf("descriptor %d %d\n", type, !!d);
    }
    av_max_alloc(1);
    int ret = ff_cbs_lcevc_list_add(list, -1);
    av_max_alloc(SIZE_MAX);
    printf("refusal %d %d %d\n", ret, list->nb_blocks, list->nb_blocks_allocated);
    if (ret != AVERROR(ENOMEM))
        return 1;
    for (int i = 0; i < 15; ++i) {
        int at = i ? (7 * i + 1) % (i + 1) : 0;
        int type = i % 3 == 0 ? 5 : 6;
        void *payload = av_refstruct_alloc_ext(1, 0, &destroyed, released);
        if (!payload || ff_cbs_lcevc_add_process_block(NULL, &frag, at, type, payload, payload) < 0)
            return 1;
        av_refstruct_unref(&payload);
    }
    LCEVCRawProcessBlock *iter = NULL;
    for (int j = 0; j <= list->nb_blocks; ++j) {
        int at = ff_cbs_lcevc_find_process_block(NULL, &frag, 6, &iter);
        printf("next %d\n", at);
        if (at < 0)
            break;
    }
    ff_cbs_lcevc_delete_process_block_type(NULL, &frag, 6);
    printf("retained %d %d %d\n", list->nb_blocks, list->nb_blocks_allocated, destroyed);
    ff_cbs_lcevc_free_process_block_list(list);
    if (destroyed != 15)
        return 1;

    /* A live guard record makes the upstream negative append observable
     * without writing outside allocated storage. */
    LCEVCRawProcessBlock rows[4] = {0};
    list->blocks = rows + 1;
    list->nb_blocks = 1;
    list->nb_blocks_allocated = 3;
    rows[0].payload_type = 77;
    ret = ff_cbs_lcevc_add_process_block(NULL, &frag, -1, 5, &marker, NULL);
    if (ret || list->nb_blocks != 2 || (rows[0].payload_type == 77) != fixed ||
        (list->blocks[1].payload == &marker) != fixed)
        return 1;

    int ext_freed = 0;
    void *extra = av_refstruct_alloc_ext(1, 0, &ext_freed, released);
    list->blocks[0].payload_type = 6;
    list->blocks[0].extension_data = extra;
    ff_cbs_lcevc_delete_process_block_type(NULL, &frag, 6);
    if (ext_freed != fixed)
        return 1;
    if (!fixed)
        av_refstruct_unref(&extra);
    return 0;
}

int main(int argc, char **argv)
{
    av_log_set_callback(diagnostic);
    if (argc == 2 && !strcmp(argv[1], "wire")) return wire();
    if (argc == 3 && !strcmp(argv[1], "bsf")) return bsf(argv[2]);
    if (argc == 3 && !strcmp(argv[1], "blocks")) return blocks(atoi(argv[2]));
    return 1;
}
