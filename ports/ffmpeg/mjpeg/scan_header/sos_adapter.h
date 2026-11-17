/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mjpeg_sos.h"

typedef struct {
    MJpegDecodeContext *s;
    const uint8_t *start;
} ViveMJPEGScanHeader;

static MJpegDecodeContext *sos_context(uint64_t job)
{
    return ((ViveMJPEGScanHeader *)(uintptr_t)job)->s;
}

bool ff_vive_sos_advance(uint64_t job, uint64_t used)
{
    ViveMJPEGScanHeader *header = (void *)(uintptr_t)job;
    header->s->gB.buffer = used ? header->start + used : header->start;
    return true;
}

bool ff_vive_sos_report(uint64_t job, uint64_t kind, uint64_t a, uint64_t b)
{
    AVCodecContext *ctx = sos_context(job)->avctx;
    switch (kind) {
    case 0: av_log(ctx, AV_LOG_WARNING, "Can not process SOS before SOF, skipping\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "sos: invalid len %d\n", (int)a); break;
    case 2: avpriv_report_missing_feature(ctx, "decode_sos: nb_components (%d)", (int)a); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "decode_sos: len(%d) mismatch %d components\n", (int)a, (int)b); break;
    case 4: av_log(ctx, AV_LOG_DEBUG, "component: %d\n", (int)a); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "decode_sos: index(%d) out of components\n", (int)a); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "decode_sos: ac/dc index out of range\n"); break;
    }
    return true;
}

bool ff_vive_sos_count(uint64_t job, uint64_t count)
{
    sos_context(job)->nb_components_sos = count;
    return true;
}

bool ff_vive_sos_bind(uint64_t job, uint64_t i, uint64_t plane, uint64_t quant, uint64_t h,
                      uint64_t v, uint64_t blocks, uint64_t dc, uint64_t ac)
{
    MJpegDecodeContext *s = sos_context(job);
    s->quant_sindex[i] = quant;
    s->nb_blocks[i] = blocks;
    s->h_scount[i] = h;
    s->v_scount[i] = v;
    s->comp_index[i] = plane;
    s->dc_index[i] = dc;
    s->ac_index[i] = ac;
    return true;
}

bool ff_vive_sos_spectral(uint64_t job, uint64_t first, uint64_t last, uint64_t high, uint64_t low)
{
    MJpegDecodeContext *s = sos_context(job);
    s->Ss = first;
    s->Se = last;
    s->Ah = high;
    s->Al = low;
    return true;
}

bool ff_vive_sos_grid(uint64_t job, uint64_t cols, uint64_t rows, uint64_t single)
{
    MJpegDecodeContext *s = sos_context(job);
    s->mb_width = cols;
    s->mb_height = rows;
    if (single)
        s->nb_blocks[0] = s->h_scount[0] = s->v_scount[0] = 1;
    return true;
}

bool ff_vive_sos_prepare(uint64_t job)
{
    MJpegDecodeContext *s = sos_context(job);
    if (s->avctx->debug & FF_DEBUG_PICT_INFO)
        av_log(s->avctx, AV_LOG_DEBUG, "%s %s p:%d >>:%d ilv:%d bits:%d skip:%d %s comp:%d\n",
               s->lossless ? "lossless" : "sequential DCT", s->rgb ? "RGB" : "",
               s->Ss, s->Al, s->Se, s->bits, s->mjpb_skiptosod,
               s->pegasus_rct ? "PRCT" : (s->rct ? "RCT" : ""), s->nb_components_sos);
    return true;
}

static void mjpeg_find_raw_scan_data(MJpegDecodeContext *s, const uint8_t **buf, size_t *size)
{
    uint64_t used;
    *buf = s->gB.buffer;
    av_assert0(vive_mjpeg_sos_raw_extent(*buf, bytestream2_get_bytes_left(&s->gB), &used));
    *size = used;
    bytestream2_skipu(&s->gB, used);
}

bool ff_vive_sos_hardware(uint64_t job, uint64_t *code)
{
    MJpegDecodeContext *s = sos_context(job);
    const uint8_t *packet;
    size_t size;
    mjpeg_find_raw_scan_data(s, &packet, &size);
    *code = (int64_t)FF_HW_CALL(s->avctx, decode_slice, packet, size);
    return true;
}

bool ff_vive_sos_jpegls(uint64_t job, uint64_t *code)
{
    MJpegDecodeContext *s = sos_context(job);
    av_assert0(s->picture_ptr == s->picture);
    *code = CONFIG_JPEGLS_DECODER ? (int64_t)ff_jpegls_decode_picture(s) : AVERROR(ENOSYS);
    return true;
}

bool ff_vive_sos_packed(uint64_t job, uint64_t *code)
{
    MJpegDecodeContext *s = sos_context(job);
    av_assert0(s->picture_ptr == s->picture);
    *code = (int64_t)ljpeg_decode_rgb_scan(s);
    return true;
}

bool ff_vive_sos_planar(uint64_t job, uint64_t *code)
{
    MJpegDecodeContext *s = sos_context(job);
    av_assert0(s->picture_ptr == s->picture);
    *code = (int64_t)ljpeg_decode_yuv_scan(s);
    return true;
}

bool ff_vive_sos_ac(uint64_t job, uint64_t *code)
{
    MJpegDecodeContext *s = sos_context(job);
    av_assert0(s->picture_ptr == s->picture);
    *code = (int64_t)mjpeg_decode_scan_progressive_ac(s);
    return true;
}

bool ff_vive_sos_dc(uint64_t job, uint64_t *code)
{
    *code = (int64_t)mjpeg_decode_scan(sos_context(job));
    return true;
}

bool ff_vive_sos_commit_unescaped(uint64_t job)
{
    MJpegDecodeContext *s = sos_context(job);
    bytestream2_skipu(&s->gB, (get_bits_count(&s->gb) + 7) / 8);
    return true;
}

int ff_mjpeg_decode_sos(MJpegDecodeContext *s)
{
    ViveMJPEGScanHeader header = {s, s->gB.buffer};
    uint8_t components[4 * MAX_COMPONENTS];
    unsigned tables = 0;
    for (int i = 0; i < MAX_COMPONENTS; i++) {
        components[4*i] = s->component_id[i];
        components[4*i + 1] = s->quant_index[i];
        components[4*i + 2] = s->h_count[i];
        components[4*i + 3] = s->v_count[i];
        for (int kind = 0; kind < 3; kind++)
            tables |= !!s->vlcs[kind][i].table << (4*kind + i);
    }
    enum AVCodecID codec = s->avctx->codec_id;
    bool raw = codec == AV_CODEC_ID_MEDIA100 || codec == AV_CODEC_ID_MJPEGB || codec == AV_CODEC_ID_THP;
    uint64_t status;
    if (!vive_mjpeg_sos_read(header.start, bytestream2_get_bytes_left(&s->gB), components,
                             sizeof(components), (uintptr_t)&header, s->nb_components, tables,
                             s->width, s->height, s->h_max, s->v_max, s->got_picture,
                             s->avctx->codec_tag == MKTAG('M','T','S','J'), s->progressive,
                             s->lossless, s->ls, CONFIG_JPEGLS_DECODER, s->rgb || s->bayer,
                             (unsigned)s->mjpb_skiptosod, s->avctx->hwaccel != NULL, raw, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
