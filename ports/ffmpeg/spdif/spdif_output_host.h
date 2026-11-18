/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "native.h"
#include "dts_host.h"
#define MAT_FRAME_SIZE 61424
#include "mat_host.h"

static IEC61937Context *iec_ctx(uint64_t raw) { return (IEC61937Context *)(uintptr_t)raw; }

bool ff_vive_iec_match(uint64_t fmt, uint64_t i, uint64_t *yes)
{
    *yes = iec_format(fmt)->streams[0]->codecpar->codec_id == spdif_codec_ids[i];
    return true;
}
bool ff_vive_iec_select(uint64_t ctx, uint64_t family) { iec_ctx(ctx)->family = family; return true; }
bool ff_vive_iec_mat_alloc(uint64_t ctx, uint64_t i, uint64_t n, uint64_t *ok)
{
    *ok = !!(iec_ctx(ctx)->hd_buf[i] = av_malloc(n));
    return true;
}
bool ff_vive_iec_release(uint64_t ctx, uint64_t which)
{
    IEC61937Context *s = iec_ctx(ctx);
    if (which) av_freep(&s->hd_buf[which-1]);
    else av_freep(&s->buffer);
    return true;
}
bool ff_vive_iec_begin(uint64_t ctx, uint64_t packet, uint64_t bits)
{
    IEC61937Context *s = iec_ctx(ctx);
    AVPacket *p = iec_packet(packet);
    s->out_buf = p->data;
    s->out_bytes = p->size;
    s->length_code = bits;
    s->use_preamble = 1;
    s->extra_bswap = 0;
    return true;
}
bool ff_vive_iec_encode(uint64_t fmt, uint64_t packet, uint64_t dts, uint64_t *status)
{
    *status = dts ? spdif_header_dts(iec_format(fmt),iec_packet(packet))
                  : spdif_header_truehd(iec_format(fmt),iec_packet(packet));
    return true;
}
bool ff_vive_iec_usage(uint64_t ctx, uint64_t *offset, uint64_t *preamble, uint64_t *bytes)
{
    IEC61937Context *s = iec_ctx(ctx);
    *offset = s->pkt_offset;
    *preamble = s->use_preamble;
    *bytes = s->out_bytes;
    return true;
}
bool ff_vive_iec_mode(uint64_t ctx, uint64_t *big, uint64_t *swap)
{
    *big = iec_ctx(ctx)->spdif_flags & SPDIF_FLAG_BIGENDIAN;
    *swap = iec_ctx(ctx)->extra_bswap;
    return true;
}
bool ff_vive_iec_header_values(uint64_t ctx, uint64_t *type, uint64_t *len)
{
    *type = iec_ctx(ctx)->data_type;
    *len = iec_ctx(ctx)->length_code;
    return true;
}
bool ff_vive_iec_put(uint64_t fmt, uint64_t word, uint64_t big)
{
    AVIOContext *out = iec_format(fmt)->pb;
    if (big) avio_wb16(out,word);
    else avio_wl16(out,word);
    return true;
}
bool ff_vive_iec_swap_buffer(uint64_t ctx, uint64_t n, uint64_t *ok)
{
    IEC61937Context *s = iec_ctx(ctx);
    av_fast_malloc(&s->buffer, &s->buffer_size, n);
    *ok = !!s->buffer;
    return true;
}
bool ff_vive_iec_swap_words(uint64_t ctx)
{
    IEC61937Context *s = iec_ctx(ctx);
    ff_spdif_bswap_buf16((uint16_t *)s->buffer, (const uint16_t *)s->out_buf, s->out_bytes >> 1);
    return true;
}
bool ff_vive_iec_write(uint64_t fmt, uint64_t ctx, uint64_t swapped)
{
    IEC61937Context *s = iec_ctx(ctx);
    avio_write(iec_format(fmt)->pb, swapped ? s->buffer : s->out_buf, s->out_bytes & ~1);
    return true;
}
bool ff_vive_iec_out_byte(uint64_t ctx, uint64_t i, uint64_t *out) { *out = iec_ctx(ctx)->out_buf[i]; return true; }
bool ff_vive_iec_padding(uint64_t fmt, uint64_t count) { ffio_fill(iec_format(fmt)->pb,0,count); return true; }
bool ff_vive_iec_output_log(uint64_t fmt, uint64_t ctx, uint64_t kind)
{
    AVFormatContext *f = iec_format(fmt);
    IEC61937Context *s = iec_ctx(ctx);
    if (!kind) avpriv_report_missing_feature(f,"Codec %d",f->streams[0]->codecpar->codec_id);
    else if (kind==1) av_log(f,AV_LOG_ERROR,"bitrate is too high\n");
    else av_log(f,AV_LOG_DEBUG,"type=%x len=%i pkt_offset=%i\n",s->data_type,s->out_bytes,s->pkt_offset);
    return true;
}
bool ff_vive_iec_type(uint64_t ctx, uint64_t tag) { iec_ctx(ctx)->data_type = tag; return true; }
bool ff_vive_iec_period(uint64_t ctx, uint64_t period) { iec_ctx(ctx)->pkt_offset = period; return true; }
bool ff_vive_iec_envelope(uint64_t ctx, uint64_t tag, uint64_t period)
{
    return ff_vive_iec_type(ctx,tag) && ff_vive_iec_period(ctx,period);
}
bool ff_vive_iec_eac_state(uint64_t ctx, uint64_t *used, uint64_t *count)
{
    *used = iec_ctx(ctx)->hd_buf_filled;
    *count = iec_ctx(ctx)->hd_buf_count;
    return true;
}
bool ff_vive_iec_eac_reserve(uint64_t ctx, uint64_t bytes, uint64_t *ok)
{
    IEC61937Context *s = iec_ctx(ctx);
    uint8_t *buf = av_fast_realloc(s->hd_buf[0], (unsigned *)&s->hd_buf_size, bytes);
    *ok = !!buf;
    if (buf) s->hd_buf[0] = buf;
    return true;
}
bool ff_vive_iec_eac_append(uint64_t ctx, uint64_t packet)
{
    IEC61937Context *s = iec_ctx(ctx);
    AVPacket *p = iec_packet(packet);
    memcpy(s->hd_buf[0] + s->hd_buf_filled,p->data,p->size);
    return true;
}
bool ff_vive_iec_eac_update(uint64_t ctx, uint64_t used, uint64_t n)
{
    iec_ctx(ctx)->hd_buf_filled = used;
    iec_ctx(ctx)->hd_buf_count = n;
    return true;
}
bool ff_vive_iec_eac_publish(uint64_t ctx, uint64_t used)
{
    IEC61937Context *s = iec_ctx(ctx);
    s->out_buf = s->hd_buf[0];
    s->out_bytes = s->length_code = used;
    return true;
}
bool ff_vive_iec_codec_log(uint64_t fmt, uint64_t kind, uint64_t a, uint64_t b, uint64_t c, uint64_t *rc)
{
    AVFormatContext *f = iec_format(fmt);
    *rc = 0;
    switch (kind) {
    case 0: av_log(f,AV_LOG_ERROR,"Wrong MPEG file format\n"); break;
    case 1: av_log(f,AV_LOG_DEBUG,"version: %i layer: %i extension: %i\n",(int)a,(int)b,(int)c); break;
    case 2:
        av_log(f,AV_LOG_ERROR,"Wrong AAC file format\n");
        *rc = spdif_adts_errors[a];
        break;
    case 3: av_log(f,AV_LOG_ERROR,"%u samples in AAC frame not supported\n",(unsigned)a); break;
    }
    return true;
}

static int spdif_write_header(AVFormatContext *s)
{
    uint64_t rc;
    return vive_spdif_output_open((uintptr_t)s, (uintptr_t)s->priv_data, AVERROR(ENOMEM), AVERROR_PATCHWELCOME, &rc)
        ? (int)rc : AVERROR_BUG;
}

static int spdif_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    IEC61937Context *ctx = s->priv_data;
    uint64_t rc;
    return vive_spdif_output_packet((uintptr_t)s,(uintptr_t)ctx,(uintptr_t)pkt,ctx->family,
                                    pkt->data,(size_t)pkt->size+AV_INPUT_BUFFER_PADDING_SIZE,
                                    pkt->size,AV_INPUT_BUFFER_PADDING_SIZE,
                                    AVERROR(ENOMEM),AVERROR(EINVAL),AVERROR_INVALIDDATA,&rc)
        ? (int)rc : AVERROR_INVALIDDATA;
}

static void spdif_deinit(AVFormatContext *s)
{
    vive_spdif_output_close((uintptr_t)s->priv_data);
}
