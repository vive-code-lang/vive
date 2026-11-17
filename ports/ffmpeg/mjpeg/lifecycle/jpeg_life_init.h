/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVCodecContext *jpeg_life_ctx(uint64_t job)
{
    return (void *)(uintptr_t)job;
}

bool ff_vive_jlife_new_frame(uint64_t job, uint64_t smv, uint64_t *ok)
{
    MJpegDecodeContext *s = jpeg_life_ctx(job)->priv_data;
    AVFrame **frame = smv ? &s->smv_frame : &s->picture;
    *frame = av_frame_alloc();
    *ok = !!*frame;
    if (!smv && *frame)
        s->picture_ptr = *frame;
    return true;
}

bool ff_vive_jlife_prepare(uint64_t job, uint64_t first, uint64_t got, uint64_t size)
{
    AVCodecContext *avctx = jpeg_life_ctx(job);
    MJpegDecodeContext *s = avctx->priv_data;
    s->avctx = avctx;
    ff_blockdsp_init(&s->bdsp);
    init_idct(avctx);
    s->buffer_size = size;
    s->buffer = NULL;
    s->first_picture = first;
    s->got_picture = got;
    s->orig_height = avctx->coded_height;
    avctx->chroma_sample_location = AVCHROMA_LOC_CENTER;
    avctx->colorspace = AVCOL_SPC_BT470BG;
    s->hwaccel_pix_fmt = s->hwaccel_sw_pix_fmt = AV_PIX_FMT_NONE;
    return true;
}

bool ff_vive_jlife_tables(uint64_t job, uint64_t *status)
{
    *status = (int64_t)init_default_huffman_tables(jpeg_life_ctx(job)->priv_data);
    return true;
}

bool ff_vive_jlife_external_tables(uint64_t job, uint64_t *status)
{
    AVCodecContext *avctx = jpeg_life_ctx(job);
    MJpegDecodeContext *s = avctx->priv_data;
    av_log(avctx, AV_LOG_INFO, "using external huffman table\n");
    bytestream2_init(&s->gB, avctx->extradata, avctx->extradata_size);
    *status = (int64_t)ff_mjpeg_decode_dht(s);
    return true;
}

bool ff_vive_jlife_external_error(uint64_t job)
{
    av_log(jpeg_life_ctx(job), AV_LOG_ERROR,
           "error using external huffman table, switching back to internal\n");
    return true;
}

bool ff_vive_jlife_polarity(uint64_t job, uint64_t polarity, uint64_t bottom)
{
    AVCodecContext *avctx = jpeg_life_ctx(job);
    MJpegDecodeContext *s = avctx->priv_data;
    s->interlace_polarity = polarity;
    if (bottom)
        av_log(avctx, AV_LOG_DEBUG, "bottom field first\n");
    return true;
}

bool ff_vive_jlife_smv_count(uint64_t job, uint64_t count)
{
    MJpegDecodeContext *s = jpeg_life_ctx(job)->priv_data;
    s->smv_frames_per_jpeg = (int32_t)count;
    return true;
}

bool ff_vive_jlife_smv_error(uint64_t job)
{
    av_log(jpeg_life_ctx(job), AV_LOG_ERROR, "Invalid number of frames per jpeg.\n");
    return true;
}

bool ff_vive_jlife_avid(uint64_t job)
{
    AVCodecContext *avctx = jpeg_life_ctx(job);
    parse_avid(avctx->priv_data, avctx->extradata, avctx->extradata_size);
    return true;
}

bool ff_vive_jlife_flip(uint64_t job)
{
    MJpegDecodeContext *s = jpeg_life_ctx(job)->priv_data;
    s->flipped = 1;
    return true;
}

av_cold int ff_mjpeg_decode_init(AVCodecContext *avctx)
{
    MJpegDecodeContext *s = avctx->priv_data;
    uint64_t status;
    return vive_mjpeg_life_init(avctx->extradata, avctx->extradata_size, (uintptr_t)avctx,
                    !s->picture_ptr, s->extern_huff && avctx->extradata,
                    avctx->field_order == AV_FIELD_BB, avctx->field_order == AV_FIELD_UNKNOWN,
                    avctx->codec_tag, avctx->codec_id == AV_CODEC_ID_SMVJPEG,
                    (uint32_t)s->smv_frames_per_jpeg, avctx->codec->id == AV_CODEC_ID_AMV,
                    (int64_t)AVERROR_INVALIDDATA, (int64_t)AVERROR(ENOMEM), &status)
            ? (int)status : AVERROR_INVALIDDATA;
}
