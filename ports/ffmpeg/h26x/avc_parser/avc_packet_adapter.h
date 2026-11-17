/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg H.264 parser, Copyright (c) 2003 Michael Niedermayer.
 * Native access to the buffered parser call and its parameter sets.
 */
#include <avc_packet.h>

typedef struct AvcParserPacket {
    AVCodecParserContext *s;
    AVCodecContext *codec;
    H264ParseContext *p;
    const uint8_t *buf;
    int size;
    const uint8_t **output;
    int *output_size;
    H2645RBSP rbsp;
    H2645NAL nal;
} AvcParserPacket;

static AvcParserPacket *avcp(uint64_t handle)
{
    return (AvcParserPacket *)(uintptr_t)handle;
}

bool vv_avcp_defaults(uint64_t h, uint64_t pict, uint64_t key, uint64_t structure, uint64_t unset)
{
    AvcParserPacket *j = avcp(h);
    j->s->pict_type = pict;
    j->s->key_frame = key;
    j->s->picture_structure = structure;
    ff_h264_sei_uninit(&j->p->sei);
    j->p->sei.common.frame_packing.arrangement_cancel_flag = (int)unset;
    j->p->sei.common.unregistered.x264_build = (int)unset;
    return true;
}

bool vv_avcp_reserve(uint64_t h, uint64_t size)
{
    H2645RBSP *rbsp = &avcp(h)->rbsp;
    av_fast_padded_malloc(&rbsp->rbsp_buffer, &rbsp->rbsp_buffer_alloc_size, size);
    return rbsp->rbsp_buffer != NULL;
}

bool vv_avcp_release(uint64_t h)
{
    av_freep(&avcp(h)->rbsp.rbsp_buffer);
    return true;
}

bool vv_avcp_extract(uint64_t h, uint64_t offset, uint64_t length, uint64_t *consumed)
{
    AvcParserPacket *j = avcp(h);
    int n = ff_h2645_extract_rbsp(j->buf + offset, length, &j->rbsp, &j->nal, 1);
    if (n < 0)
        return false;
    *consumed = n;
    return true;
}

bool vv_avcp_header(uint64_t h, uint64_t *byte)
{
    H2645NAL *nal = &avcp(h)->nal;
    if (init_get_bits8(&nal->gb, nal->data, nal->size) < 0)
        return false;
    *byte = get_bits(&nal->gb, 8);
    return true;
}

bool vv_avcp_tag(uint64_t h, uint64_t ref, uint64_t kind)
{
    H2645NAL *nal = &avcp(h)->nal;
    nal->ref_idc = ref;
    nal->type = kind;
    return true;
}

bool vv_avcp_sps(uint64_t h)
{
    AvcParserPacket *j = avcp(h);
    ff_h264_decode_seq_parameter_set(&j->nal.gb, j->codec, &j->p->ps, 0);
    return true;
}

bool vv_avcp_pps(uint64_t h)
{
    AvcParserPacket *j = avcp(h);
    ff_h264_decode_picture_parameter_set(&j->nal.gb, j->codec, &j->p->ps, j->nal.size_bits);
    return true;
}

bool vv_avcp_sei(uint64_t h)
{
    AvcParserPacket *j = avcp(h);
    ff_h264_sei_decode(&j->p->sei, &j->nal.gb, &j->p->ps, j->codec);
    return true;
}

bool vv_avcp_slice(uint64_t h)
{
    AvcParserPacket *j = avcp(h);
    return avc_parse_slice(j->s, j->codec, &j->nal) == 0;
}

bool vv_avcp_bad_size(uint64_t h, uint64_t size, uint64_t remaining)
{
    av_log(avcp(h)->codec, AV_LOG_ERROR, "Invalid NAL unit size (%d > %d).\n", (int)size, (int)remaining);
    return true;
}

bool vv_avcp_missing(uint64_t h, uint64_t size)
{
    av_log(avcp(h)->codec, AV_LOG_ERROR, "missing picture in access unit with size %d\n", (int)size);
    return true;
}

bool vv_avcp_first(uint64_t h)
{
    avcp(h)->p->got_first = 1;
    return true;
}

bool vv_avcp_extra(uint64_t h)
{
    AvcParserPacket *j = avcp(h);
    ff_h264_decode_extradata(j->codec->extradata, j->codec->extradata_size,
                             &j->p->ps, &j->p->is_avc, &j->p->nal_length_size,
                             j->codec->err_recognition, j->codec);
    return true;
}

bool vv_avcp_boundary(uint64_t h, uint64_t *next)
{
    AvcParserPacket *j = avcp(h);
    *next = h264_find_frame_end(j->p, j->buf, j->size, j->codec);
    return true;
}

bool vv_avcp_combine(uint64_t h, uint64_t next)
{
    AvcParserPacket *j = avcp(h);
    return ff_combine_frame(&j->p->pc, (int)next, &j->buf, &j->size) >= 0;
}

bool vv_avcp_replay(uint64_t h, uint64_t next)
{
    AvcParserPacket *j = avcp(h);
    ParseContext *pc = &j->p->pc;
    int offset = (int)next;
    av_assert1(pc->last_index + offset >= 0);
    h264_find_frame_end(j->p, pc->buffer + pc->last_index + offset, -offset, j->codec);
    return true;
}

bool vv_avcp_no_output(uint64_t h, uint64_t *size)
{
    AvcParserPacket *j = avcp(h);
    *j->output = NULL;
    *j->output_size = 0;
    *size = j->size;
    return true;
}

bool vv_avcp_visit(uint64_t h)
{
    AvcParserPacket *j = avcp(h);
    uint64_t status;
    return vive_avc_packet_nals(j->buf, j->size, h, j->p->is_avc, j->p->nal_length_size,
                                AVERROR(ENOMEM), &status);
}

bool vv_avcp_timing(uint64_t h, uint64_t *rn, uint64_t *rd, uint64_t *tn, uint64_t *td,
                    uint64_t *cpb, uint64_t *dpb, uint64_t *sync)
{
    AvcParserPacket *j = avcp(h);
    *rn = j->codec->framerate.num;
    *rd = j->codec->framerate.den;
    *tn = j->codec->pkt_timebase.num;
    *td = j->codec->pkt_timebase.den;
    *cpb = j->p->sei.picture_timing.cpb_removal_delay;
    *dpb = j->p->sei.picture_timing.dpb_output_delay;
    *sync = j->p->sei.buffering_period.present;
    return true;
}

bool vv_avcp_publish_timing(uint64_t h, uint64_t sync, uint64_t cpb, uint64_t dpb, uint64_t flags)
{
    AVCodecParserContext *s = avcp(h)->s;
    s->dts_sync_point = (int)sync;
    s->dts_ref_dts_delta = (int)cpb;
    s->pts_dts_delta = (int)dpb;
    s->flags = (int)flags;
    return true;
}

bool vv_avcp_stamps(uint64_t h, uint64_t *dts, uint64_t *pts, uint64_t *reference)
{
    AvcParserPacket *j = avcp(h);
    *dts = j->s->dts;
    *pts = j->s->pts;
    *reference = j->p->reference_dts;
    return true;
}

bool vv_avcp_publish_stamps(uint64_t h, uint64_t dts, uint64_t pts, uint64_t reference)
{
    AvcParserPacket *j = avcp(h);
    j->s->dts = dts;
    j->s->pts = pts;
    j->p->reference_dts = reference;
    return true;
}

bool vv_avcp_output(uint64_t h)
{
    AvcParserPacket *j = avcp(h);
    *j->output = j->buf;
    *j->output_size = j->size;
    return true;
}

static int h264_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                      const uint8_t **out, int *out_size, const uint8_t *buf, int size)
{
    AvcParserPacket j = { .s = s, .codec = avctx, .p = s->priv_data, .buf = buf,
                          .size = size, .output = out, .output_size = out_size };
    uint64_t next;
    if (!vive_avc_packet_parse((uintptr_t)&j, size, s->flags, j.p->got_first,
                               avctx->extradata_size, &next))
        return AVERROR_BUG;
    return (int)next;
}

bool vv_avcp_seed(uint64_t parser, uint64_t reference, uint64_t frame_num)
{
    H264ParseContext *p = (H264ParseContext *)(uintptr_t)parser;
    p->reference_dts = reference;
    p->last_frame_num = frame_num;
    return true;
}

bool vv_avcp_drop_buffer(uint64_t parser)
{
    H264ParseContext *p = (H264ParseContext *)(uintptr_t)parser;
    av_freep(&p->pc.buffer);
    return true;
}

bool vv_avcp_drop_sei(uint64_t parser)
{
    H264ParseContext *p = (H264ParseContext *)(uintptr_t)parser;
    ff_h264_sei_uninit(&p->sei);
    return true;
}

bool vv_avcp_drop_parameters(uint64_t parser)
{
    H264ParseContext *p = (H264ParseContext *)(uintptr_t)parser;
    ff_h264_ps_uninit(&p->ps);
    return true;
}

static av_cold int init(AVCodecParserContext *s)
{
    return vive_avc_packet_init((uintptr_t)s->priv_data) ? 0 : AVERROR_BUG;
}

static av_cold void h264_close(AVCodecParserContext *s)
{
    vive_avc_packet_close((uintptr_t)s->priv_data);
}
