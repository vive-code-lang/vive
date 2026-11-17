/* SPDX-License-Identifier: LGPL-2.1-or-later */
static size_t svq3_reader_span(const GetBitContext *gb)
{
    return get_bits_bytesize(gb, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE;
}

static int svq3_decode_slice_header(AVCodecContext *avctx)
{
    SVQ3Context *s = avctx->priv_data;
    uint8_t state[24] = {0};
    uint64_t error, h, len, count, kind, number, quant, adaptive;
    vive_ff_load_bits(state, &s->gb);
    av_assert0(vive_svq3_envelope(s->gb.buffer, svq3_reader_span(&s->gb), state, sizeof(state),
                                  &error, &h, &len, &count));
    vive_ff_store_bits(&s->gb, state);
    if (error) {
        av_log(avctx, AV_LOG_ERROR, "unsupported slice header (%02X)\n", (unsigned)h);
        return -1;
    }
    av_fast_padded_malloc(&s->slice_buf, &s->slice_buf_size, count + len - 1);
    if (!s->slice_buf)
        return AVERROR(ENOMEM);
    av_assert0(vive_svq3_unpack(s->gb.buffer, svq3_reader_span(&s->gb), state, sizeof(state),
                               s->slice_buf, s->slice_buf_size, len, count, s->watermark_key, &error));
    vive_ff_store_bits(&s->gb, state);
    if (error) {
        av_log(avctx, AV_LOG_ERROR, "slice after bitstream end\n");
        return AVERROR_INVALIDDATA;
    }
    init_get_bits(&s->gb_slice, s->slice_buf, count * 8);
    vive_ff_load_bits(state, &s->gb_slice);
    av_assert0(vive_svq3_slice_syntax(s->slice_buf, svq3_reader_span(&s->gb_slice), state, sizeof(state),
               h, s->mb_num, s->has_watermark, &error, &kind, &number, &quant, &adaptive));
    vive_ff_store_bits(&s->gb_slice, state);
    if (error == 1) {
        av_log(avctx, AV_LOG_ERROR, "illegal slice type %u \n", (unsigned)kind);
        return -1;
    }
    s->slice_type = ff_h264_golomb_to_pict_type[kind];
    if (error == 2) {
        avpriv_report_missing_feature(avctx, "Media key encryption");
        return AVERROR_PATCHWELCOME;
    }
    s->slice_num = number; s->qscale = quant; s->adaptive_quant = adaptive;
    if (error) return AVERROR_INVALIDDATA;
    av_assert0(vive_svq3_slice_modes((const uint8_t *)s->mb2br_xy, 4ULL * s->mb_stride * (s->mb_height + 1),
               (uint8_t *)s->intra4x4_pred_mode, 16ULL * s->mb_stride, s->mb_x, s->mb_y, s->mb_width,
               s->mb_stride, s->mb_xy, HAVE_BIGENDIAN));
    return 0;
}

static int svq3_decode_extradata(AVCodecContext *avctx, SVQ3Context *s, int at)
{
    const uint8_t *src = avctx->extradata + at + 8;
    const unsigned size = AV_RB32(src - 4);
    const size_t span = avctx->extradata_size - at - 8 + (size_t)AV_INPUT_BUFFER_PADDING_SIZE;
    uint8_t state[24] = {0};
    GetBitContext gb;
    uint64_t w, h, error, half, third, delay, unknown, watermark;
    if (size > avctx->extradata_size - at - 8)
        return AVERROR_INVALIDDATA;
    init_get_bits(&gb, src, size * 8);
    vive_ff_load_bits(state, &gb);
    av_assert0(vive_svq3_sequence_size(src, span, state, sizeof(state), &w, &h));
    int ret = ff_set_dimensions(avctx, w, h);
    if (ret < 0)
        return ret;
    av_assert0(vive_svq3_sequence_flags(src, span, state, sizeof(state), &error, &half, &third,
                                        &delay, &unknown, &watermark));
    s->halfpel_flag=half; s->thirdpel_flag=third; s->low_delay=delay; avctx->has_b_frames=!delay;
    av_log(avctx, AV_LOG_DEBUG, "Unknown fields %d %d %d %d %d\n", (int)(unknown>>4)&1,
           (int)(unknown>>3)&1, (int)(unknown>>2)&1, (int)(unknown>>1)&1, (int)unknown&1);
    if (error)
        return AVERROR_INVALIDDATA;
    s->has_watermark=watermark;
    if (!watermark)
        return 0;
#if CONFIG_ZLIB
    uint64_t u1,u2,u3,u4,offset,capacity;
    av_assert0(vive_svq3_watermark(src, span, state, sizeof(state), &error, &w, &h,
                                  &u1, &u2, &u3, &u4, &offset, &capacity));
    if (error)
        return AVERROR_INVALIDDATA;
    av_log(avctx, AV_LOG_DEBUG, "watermark size: %ux%u\n", (unsigned)w, (unsigned)h);
    av_log(avctx, AV_LOG_DEBUG, "u1: %x u2: %x u3: %x compressed data size: %d offset: %d\n",
           (unsigned)u1, (unsigned)u2, (unsigned)u3, (int)u4, (int)offset);
    unsigned long actual=capacity;
    uint8_t *buf=av_malloc(actual);
    if (!buf)
        return AVERROR(ENOMEM);
    if (uncompress(buf,&actual,src+offset,size-offset)!=Z_OK) {
        av_log(avctx,AV_LOG_ERROR,"could not uncompress watermark logo\n");
        av_free(buf);
        return AVERROR_EXTERNAL;
    }
    unsigned key=av_bswap16(av_crc(av_crc_get_table(AV_CRC_16_CCITT),0,buf,actual));
    s->watermark_key=key<<16|key;
    av_log(avctx,AV_LOG_DEBUG,"watermark key %#"PRIx32"\n",s->watermark_key);
    av_free(buf);
    return 0;
#else
    av_log(avctx,AV_LOG_ERROR,"this svq3 file contains watermark which need zlib support compiled in\n");
    return AVERROR(ENOSYS);
#endif
}
