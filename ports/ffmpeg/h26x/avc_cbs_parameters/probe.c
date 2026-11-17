/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/cbs_h264.h"
#include "libavcodec/cbs_internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

static void diagnostic(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_ERROR || level == AV_LOG_TRACE) {
        printf("L%d ", level);
        vprintf(fmt, args);
    }
}

static void trace(int start, int length, const char *name, const int *subs, int64_t value)
{
    printf("F%d,%d %s", start, length, name);
    for (int i = 0; subs && i < subs[0]; ++i)
        printf(":%d", subs[i+1]);
    printf("=%"PRId64"\n", value);
}

static void trace_read(void *unused, GetBitContext *gb, int length, const char *name,
                       const int *subs, int64_t value)
{
    trace(get_bits_count(gb), length, name, subs, value);
}

static void trace_write(void *unused, PutBitContext *pb, int length, const char *name,
                        const int *subs, int64_t value)
{
    trace(put_bits_count(pb), length, name, subs, value);
}

static void snapshot(CodedBitstreamUnit *u)
{
    if (!u->content)
        return;
    if (u->type == H264_NAL_SPS) {
        fwrite(u->content, 1, sizeof(H264RawSPS), stdout);
    } else if (u->type == H264_NAL_SPS_EXT) {
        fwrite(u->content, 1, sizeof(H264RawSPSExtension), stdout);
    } else {
        H264RawPPS p = *(H264RawPPS *)u->content;
        const uint8_t *map = p.slice_group_id;
        p.slice_group_id = NULL;
        p.slice_group_id_ref = NULL;
        fwrite(&p, 1, sizeof(p), stdout);
        printf("MAP%d\n", !!map);
        if (map)
            fwrite(map, 1, (size_t)p.pic_size_in_map_units_minus1 + 1, stdout);
    }
}

static int write_one(CodedBitstreamContext *c, CodedBitstreamUnit *u, unsigned cap, int offset)
{
    uint8_t *out = av_malloc(cap + AV_INPUT_BUFFER_PADDING_SIZE);
    PutBitContext pb;
    memset(out, 0xa5, cap + AV_INPUT_BUFFER_PADDING_SIZE);
    init_put_bits(&pb, out, cap);
    put_bits(&pb, offset, 0);
    int ret = c->codec->write_unit(c, u, &pb);
    printf("W%d:%d\n", ret, put_bits_count(&pb));
    flush_put_bits(&pb);
    fwrite(out, 1, put_bytes_output(&pb), stdout);
    av_free(out);
    return ret;
}

static void invalid_field(CodedBitstreamUnit *u)
{
    if (u->type == H264_NAL_SPS) {
        H264RawSPS *p = u->content;
        if (p->vui_parameters_present_flag)
            p->reserved_zero_2bits = 1;
        else
            p->vui.max_num_reorder_frames = 9;
    } else if (u->type == H264_NAL_SPS_EXT) {
        ((H264RawSPSExtension *)u->content)->aux_format_idc = 7;
    } else {
        H264RawPPS *p = u->content;
        if (p->slice_group_id)
            p->slice_group_id = NULL;
        else if (p->more_rbsp_data)
            p->second_chroma_qp_index_offset = 50;
        else
            p->second_chroma_qp_index_offset = p->chroma_qp_index_offset + 1;
    }
}

int main(void)
{
    uint8_t header[10];
    CodedBitstreamContext *c = NULL;
    av_log_set_callback(diagnostic);
    if (ff_cbs_init(&c, AV_CODEC_ID_H264, NULL) < 0)
        return 1;
    c->trace_enable = 1;
    c->trace_read_callback = trace_read;
    c->trace_write_callback = trace_write;
    unsigned record = 0;
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned kind = header[0], flags = header[1], n = AV_RB32(header + 2);
        unsigned limit = AV_RB32(header + 6);
        if (!kind) {
            ff_cbs_flush(c);
            continue;
        }
        AVBufferRef *raw = av_buffer_allocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!raw || fread(raw->data, 1, n, stdin) != n)
            return 2;
        CodedBitstreamUnit u = { .type = kind, .data = raw->data, .data_ref = raw, .data_size = n };
        printf("REC%u:%u:%u\n", ++record, kind, n);
        av_max_alloc(limit ? limit : INT_MAX);
        int ret = c->codec->read_unit(c, &u);
        av_max_alloc(INT_MAX);
        printf("R%d:%d\n", ret, !!u.content);
        snapshot(&u);
        if ((flags & 1) && ret < 0) {
            fprintf(stderr, "valid record %u, NAL %u: %s\n", record, kind, av_err2str(ret));
            return 3;
        }
        if (limit && ret != AVERROR(ENOMEM))
            return 4;
        if (ret >= 0 && flags & 1) {
            unsigned cap = 2 * n + 256;
            if (write_one(c, &u, cap, 0) < 0)
                return 5;
            if (flags & 2) {
                for (int bytes = 2; bytes <= 16; bytes *= 2)
                    write_one(c, &u, bytes, bytes & 7);
                invalid_field(&u);
                if (write_one(c, &u, cap, 0) >= 0)
                    return 6;
            }
        }
        av_refstruct_unref(&u.content_ref);
        av_buffer_unref(&u.data_ref);
    }
    ff_cbs_close(&c);
    return ferror(stdin) || ferror(stdout);
}
