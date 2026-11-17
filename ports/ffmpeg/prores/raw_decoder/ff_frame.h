/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libavcodec/prores_raw.c, Copyright (c) 2023-2025 Paul B Mahol and 2025 Lynne. */
#include "raw_frame_api.h"

typedef struct RawFrameJob {
    AVCodecContext *avctx;
    ProResRAWContext *raw;
    AVFrame *frame;
    AVPacket *packet;
    int error;
} RawFrameJob;

static RawFrameJob *raw_job(uint64_t key)
{
    return (RawFrameJob *)(uintptr_t)key;
}

static bool raw_frame_status(RawFrameJob *j, int result)
{
    if (result < 0)
        j->error = result;
    return result >= 0;
}

bool ff_vive_prr_profile(uint64_t key, uint64_t profile)
{
    raw_job(key)->avctx->profile = profile == 1 ? AV_PROFILE_PRORES_RAW : AV_PROFILE_PRORES_RAW_HQ;
    return true;
}

bool ff_vive_prr_unsupported(uint64_t key, uint64_t reason, uint64_t detail)
{
    RawFrameJob *j = raw_job(key);
    if (reason == 1)
        avpriv_request_sample(j->avctx, "Profile %d", (int)detail);
    if (reason == 2)
        avpriv_request_sample(j->avctx, "Version %d", (int)detail);
    j->error = AVERROR_PATCHWELCOME;
    return true;
}

bool ff_vive_prr_version(uint64_t key, uint64_t version)
{
    raw_job(key)->raw->version = version;
    return true;
}

bool ff_vive_prr_resize(uint64_t key, uint64_t width, uint64_t height)
{
    RawFrameJob *j = raw_job(key);
    av_log(j->avctx, AV_LOG_WARNING, "picture resolution change: %ix%i -> %ix%i\n",
           j->avctx->width, j->avctx->height, (int)width, (int)height);
    return raw_frame_status(j, ff_set_dimensions(j->avctx, width, height));
}

bool ff_vive_prr_coded_size(uint64_t key, uint64_t width, uint64_t height)
{
    AVCodecContext *avctx = raw_job(key)->avctx;
    avctx->coded_width = width;
    avctx->coded_height = height;
    return true;
}

bool ff_vive_prr_choose_format(uint64_t key)
{
    RawFrameJob *j = raw_job(key);
    j->raw->pix_fmt = AV_PIX_FMT_BAYER_RGGB16;
    int ret = get_pixel_format(j->avctx, j->raw->pix_fmt);
    if (!raw_frame_status(j, ret))
        return false;
    j->avctx->pix_fmt = ret;
    return true;
}

bool ff_vive_prr_invalid_alignment(uint64_t key, uint64_t alignment)
{
    av_log(raw_job(key)->avctx, AV_LOG_ERROR, "Invalid tile alignment %d (max 4)\n", (int)alignment);
    return true;
}

bool ff_vive_prr_grid(uint64_t key, uint64_t across, uint64_t down, uint64_t count)
{
    RawFrameJob *j = raw_job(key);
    ProResRAWContext *s = j->raw;
    s->nb_tw = across;
    s->nb_th = down;
    s->nb_tiles = count;
    s->th = 16;
    av_log(j->avctx, AV_LOG_DEBUG, "%dx%d | nb_tiles: %d\n", s->nb_tw, s->nb_th, s->nb_tiles);
    av_fast_mallocz(&s->tiles, &s->tiles_size, count * sizeof(*s->tiles));
    return s->tiles || raw_frame_status(j, AVERROR(ENOMEM));
}

bool ff_vive_prr_tile(uint64_t key, uint64_t index, uint64_t offset, uint64_t size,
                      uint64_t x, uint64_t y, uint64_t exponent)
{
    RawFrameJob *j = raw_job(key);
    TileContext *tile = &j->raw->tiles[index];
    bytestream2_init(&tile->gb, j->packet->data + offset, size);
    tile->x = x;
    tile->y = y;
    tile->log2_nb_blocks = exponent;
    return true;
}

bool ff_vive_prr_buffer(uint64_t key, uint64_t *hardware)
{
    RawFrameJob *j = raw_job(key);
    if (!raw_frame_status(j, ff_thread_get_buffer(j->avctx, j->frame, 0)))
        return false;
    j->raw->frame = j->frame;
    *hardware = !!j->avctx->hwaccel;
    return true;
}

bool ff_vive_prr_execute(uint64_t key)
{
    RawFrameJob *j = raw_job(key);
    j->avctx->execute2(j->avctx, decode_tiles, j->frame, NULL, j->raw->nb_tiles);
    return true;
}

bool ff_vive_prr_hw_alloc(uint64_t key)
{
    RawFrameJob *j = raw_job(key);
    return raw_frame_status(j, ff_hwaccel_frame_priv_alloc(j->avctx, &j->raw->hwaccel_picture_private));
}

bool ff_vive_prr_hw_start(uint64_t key)
{
    RawFrameJob *j = raw_job(key);
    return raw_frame_status(j, ffhwaccel(j->avctx->hwaccel)->start_frame(
                            j->avctx, j->packet->buf, j->packet->data, j->packet->size));
}

bool ff_vive_prr_hw_slice(uint64_t key, uint64_t index)
{
    RawFrameJob *j = raw_job(key);
    const GetByteContext *gb = &j->raw->tiles[index].gb;
    return raw_frame_status(j, ffhwaccel(j->avctx->hwaccel)->decode_slice(
                            j->avctx, gb->buffer, gb->buffer_end - gb->buffer));
}

bool ff_vive_prr_hw_end(uint64_t key)
{
    RawFrameJob *j = raw_job(key);
    return raw_frame_status(j, ffhwaccel(j->avctx->hwaccel)->end_frame(j->avctx));
}

bool ff_vive_prr_hw_drop(uint64_t key)
{
    av_refstruct_unref(&raw_job(key)->raw->hwaccel_picture_private);
    return true;
}

static int decode_frame(AVCodecContext *avctx, AVFrame *frame, int *got, AVPacket *packet)
{
    ProResRAWContext *s = avctx->priv_data;
    RawFrameJob j = { avctx, s, frame, packet, AVERROR_INVALIDDATA };
    uint64_t produced;
    if (!vive_prores_raw_decode_frame((uintptr_t)&j, packet->data, packet->size, avctx->codec_tag,
                                      avctx->skip_frame >= AVDISCARD_ALL, avctx->width, avctx->height,
                                      s->version, s->pix_fmt == AV_PIX_FMT_BAYER_RGGB16,
                                      s->prodsp.idct_permutation, 64, s->qmat, 64, &produced))
        return j.error;
    if (produced) {
        frame->pict_type = AV_PICTURE_TYPE_I;
        frame->flags |= AV_FRAME_FLAG_KEY;
        *got = 1;
    }
    return packet->size;
}
