/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

static double venc_stat_number(uint64_t bits)
{
    double value;
    memcpy(&value, &bits, sizeof(value));
    return value;
}

bool venc_stat_frame_clock(uint64_t frame, uint64_t *pts, uint64_t *n, uint64_t *d, uint64_t *data)
{
    const AVFrame *p = (const AVFrame *)(uintptr_t)frame;
    *pts = p->pts;
    *n = p->time_base.num;
    *d = p->time_base.den;
    *data = p->opaque_ref ? (uintptr_t)p->opaque_ref->data : 0;
    return true;
}

bool venc_stat_packet_clock(uint64_t pkt, uint64_t *pts, uint64_t *n, uint64_t *d, uint64_t *data)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)pkt;
    *pts = p->pts;
    *n = p->time_base.num;
    *d = p->time_base.den;
    *data = p->opaque_ref ? (uintptr_t)p->opaque_ref->data : 0;
    return true;
}

bool venc_stat_input_clock(uint64_t data, uint64_t *pts, uint64_t *n, uint64_t *d)
{
    const FrameData *fd = (const FrameData *)(uintptr_t)data;
    *pts = fd->dec.pts;
    *n = fd->dec.tb.num;
    *d = fd->dec.tb.den;
    return true;
}

bool venc_stat_io_context(uint64_t stats, uint64_t *io)
{
    *io = (uintptr_t)((EncStats *)(uintptr_t)stats)->io;
    return true;
}

bool venc_stat_lock(uint64_t stats, uint64_t acquire)
{
    pthread_mutex_t *lock = &((EncStats *)(uintptr_t)stats)->lock;
    if (acquire) pthread_mutex_lock(lock);
    else         pthread_mutex_unlock(lock);
    return true;
}

bool venc_stat_component_count(uint64_t stats, uint64_t *n)
{
    *n = ((EncStats *)(uintptr_t)stats)->nb_components;
    return true;
}

bool venc_stat_component(uint64_t stats, uint64_t i, uint64_t *handle, uint64_t *kind)
{
    const EncStatsComponent *c = &((EncStats *)(uintptr_t)stats)->components[i];
    *handle = (uintptr_t)c;
    *kind = c->type;
    return true;
}

bool venc_stat_literal(uint64_t io, uint64_t component)
{
    const EncStatsComponent *c = (const EncStatsComponent *)(uintptr_t)component;
    avio_write((AVIOContext *)(uintptr_t)io, c->str, c->str_len);
    return true;
}

bool venc_stat_file_index(uint64_t ost, uint64_t *i)
{
    *i = ((OutputStream *)(uintptr_t)ost)->file->index;
    return true;
}

bool venc_stat_stream_index(uint64_t ost, uint64_t *i)
{
    *i = ((OutputStream *)(uintptr_t)ost)->index;
    return true;
}

bool venc_stat_decoded_frame(uint64_t data, uint64_t *seq)
{
    *seq = ((const FrameData *)(uintptr_t)data)->dec.frame_num;
    return true;
}

bool venc_stat_sample_total(uint64_t ost, uint64_t *n)
{
    *n = ((OutputStream *)(uintptr_t)ost)->enc->samples_encoded;
    return true;
}

bool venc_stat_frame_samples(uint64_t frame, uint64_t *n)
{
    *n = ((const AVFrame *)(uintptr_t)frame)->nb_samples;
    return true;
}

bool venc_stat_dts(uint64_t pkt, uint64_t *ts)
{
    *ts = ((const AVPacket *)(uintptr_t)pkt)->dts;
    return true;
}

bool venc_stat_size(uint64_t pkt, uint64_t *size)
{
    *size = ((const AVPacket *)(uintptr_t)pkt)->size;
    return true;
}

bool venc_stat_duration(uint64_t pkt, uint64_t *duration)
{
    *duration = ((const AVPacket *)(uintptr_t)pkt)->duration;
    return true;
}

bool venc_stat_key_flag(uint64_t pkt, uint64_t *yes)
{
    *yes = !!(((const AVPacket *)(uintptr_t)pkt)->flags & AV_PKT_FLAG_KEY);
    return true;
}

bool venc_stat_total_size(uint64_t ost, uint64_t *bytes)
{
    *bytes = ep_from_enc(((OutputStream *)(uintptr_t)ost)->enc)->data_size;
    return true;
}

bool venc_stat_write_i32(uint64_t io, uint64_t value)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%d", (int)value);
    return true;
}

bool venc_stat_write_i64(uint64_t io, uint64_t value)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%"PRId64, (int64_t)value);
    return true;
}

bool venc_stat_write_u64(uint64_t io, uint64_t value)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%"PRIu64, value);
    return true;
}

bool venc_stat_write_timebase(uint64_t io, uint64_t n, uint64_t d)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%d/%d", (int)n, (int)d);
    return true;
}

bool venc_stat_write_double(uint64_t io, uint64_t bits)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%g", venc_stat_number(bits));
    return true;
}

bool venc_stat_write_key(uint64_t io, uint64_t key)
{
    avio_write((AVIOContext *)(uintptr_t)io, (const uint8_t *)(key ? "K" : "N"), 1);
    return true;
}

bool venc_stat_invalid(void)
{
    av_assert0(0);
    return true;
}

bool venc_stat_end_line(uint64_t io)
{
    AVIOContext *s = (AVIOContext *)(uintptr_t)io;
    avio_w8(s, '\n');
    avio_flush(s);
    return true;
}

bool venc_stat_quality_data(uint64_t pkt, uint64_t *sd)
{
    *sd = (uintptr_t)av_packet_get_side_data((const AVPacket *)(uintptr_t)pkt, AV_PKT_DATA_QUALITY_STATS, NULL);
    return true;
}

bool venc_stat_quality_fields(uint64_t sd, uint64_t *quality, uint64_t *picture)
{
    const uint8_t *s = (const uint8_t *)(uintptr_t)sd;
    *quality = (int32_t)AV_RL32(s);
    *picture = s[4];
    return true;
}

bool venc_stat_store_quality(uint64_t ost, uint64_t q)
{
    atomic_store(&((OutputStream *)(uintptr_t)ost)->quality, (int)q);
    return true;
}

bool venc_stat_psnr_enabled(uint64_t ost, uint64_t *yes)
{
    *yes = !!(((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->flags & AV_CODEC_FLAG_PSNR);
    return true;
}

bool venc_stat_errors_present(uint64_t sd, uint64_t *n)
{
    *n = ((const uint8_t *)(uintptr_t)sd)[5];
    return true;
}

bool venc_stat_picture_error(uint64_t sd, uint64_t *sum)
{
    *sum = AV_RL64((const uint8_t *)(uintptr_t)sd + 8);
    return true;
}

bool venc_stat_dimensions(uint64_t ost, uint64_t *width, uint64_t *height)
{
    const AVCodecContext *ctx = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    *width = ctx->width;
    *height = ctx->height;
    return true;
}

bool venc_stat_vstats_opened(uint64_t *file)
{
    *file = (uintptr_t)vstats_file;
    return true;
}

bool venc_stat_open_vstats(uint64_t *code)
{
    vstats_file = fopen(vstats_filename, "w");
    if (vstats_file) {
        *code = 0;
    } else {
        perror("fopen");
        *code = AVERROR(errno);
    }
    return true;
}

bool venc_stat_version(uint64_t *v)
{
    *v = vstats_version;
    return true;
}

bool venc_stat_packet_number(uint64_t ost, uint64_t *number)
{
    *number = ep_from_enc(((OutputStream *)(uintptr_t)ost)->enc)->packets_encoded;
    return true;
}

bool venc_stat_header_v1(uint64_t number, uint64_t q)
{
    fprintf(vstats_file, "frame= %5"PRId64" q= %2.1f ", (int64_t)number, venc_stat_number(q));
    return true;
}

bool venc_stat_header_v2(uint64_t file, uint64_t stream, uint64_t number, uint64_t q)
{
    fprintf(vstats_file, "out= %2d st= %2d frame= %5"PRId64" q= %2.1f ", (int)file, (int)stream,
            (int64_t)number, venc_stat_number(q));
    return true;
}

bool venc_stat_print_psnr(uint64_t value)
{
    fprintf(vstats_file, "PSNR= %6.2f ", venc_stat_number(value));
    return true;
}

bool venc_stat_print_size(uint64_t size)
{
    fprintf(vstats_file, "f_size= %6d ", (int)size);
    return true;
}

bool venc_stat_packet_timebase(uint64_t pkt, uint64_t *n, uint64_t *d)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)pkt;
    *n = p->time_base.num;
    *d = p->time_base.den;
    return true;
}

bool venc_stat_encoder_timebase(uint64_t ost, uint64_t *n, uint64_t *d)
{
    const AVCodecContext *c = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    *n = c->time_base.num;
    *d = c->time_base.den;
    return true;
}

bool venc_stat_print_rates(uint64_t size, uint64_t elapsed, uint64_t rate, uint64_t average)
{
    fprintf(vstats_file, "s_size= %8.0fKiB time= %0.3f br= %7.1fkbits/s avg_br= %7.1fkbits/s ",
            venc_stat_number(size), venc_stat_number(elapsed), venc_stat_number(rate), venc_stat_number(average));
    return true;
}

bool venc_stat_print_picture(uint64_t picture)
{
    fprintf(vstats_file, "type= %c\n", av_get_picture_type_char(picture));
    return true;
}
