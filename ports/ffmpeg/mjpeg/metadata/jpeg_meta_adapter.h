/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jpeg_meta_events.h"

bool ff_vive_jmeta_size(uint64_t job, uint64_t comment, uint64_t *status, uint64_t *size,
                        uint64_t *invalid, uint64_t *nomem)
{
    int length = 0;
    *status = (int64_t)mjpeg_parse_len(jmeta(job)->s, &length, comment ? "com" : "app");
    *size = length;
    *invalid = (int64_t)AVERROR_INVALIDDATA;
    *nomem = (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_jmeta_cursor(uint64_t job, uint64_t at)
{
    ViveJPEGMarker *m = jmeta(job);
    m->s->gB.buffer = m->base + at;
    return true;
}

bool ff_vive_jmeta_flags(uint64_t job, uint64_t *strict, uint64_t *picture, uint64_t *codes,
                         uint64_t *bayer, uint64_t *got, uint64_t *rgb, uint64_t *pegasus, uint64_t *tag)
{
    MJpegDecodeContext *s = jmeta(job)->s;
    *strict = !!(s->avctx->err_recognition & AV_EF_EXPLODE);
    *picture = !!(s->avctx->debug & FF_DEBUG_PICT_INFO);
    *codes = !!(s->avctx->debug & FF_DEBUG_STARTCODE);
    *bayer = s->bayer; *got = s->got_picture; *rgb = s->rgb;
    *pegasus = s->pegasus_rct; *tag = s->avctx->codec_tag;
    return true;
}

bool ff_vive_jmeta_note(uint64_t job, uint64_t at, uint64_t kind, uint64_t a,
                        uint64_t b, uint64_t c, uint64_t d)
{
    AVCodecContext *ctx = jmeta(job)->s->avctx;
    ff_vive_jmeta_cursor(job, at);
    switch ((enum ViveJPEGEvent)kind) {
    case JPEG_EVENT_STUB: av_log(ctx, AV_LOG_VERBOSE, "skipping APPx stub (len=%"PRId32")\n", (int32_t)a); break;
    case JPEG_EVENT_MARKER: av_log(ctx, AV_LOG_DEBUG, "APPx (%s / %8X) len=%d\n", av_fourcc2str(av_bswap32(a)), (unsigned)a, (int)b); break;
    case JPEG_EVENT_AVI: av_log(ctx, AV_LOG_DEBUG, "polarity %d\n", (int)a); break;
    case JPEG_EVENT_JFIF: av_log(ctx, AV_LOG_INFO, "mjpeg: JFIF header found (version: %x.%x) SAR=%d/%d\n", (unsigned)a,(unsigned)b,(int)c,(int)d); break;
    case JPEG_EVENT_ADOBE: av_log(ctx, AV_LOG_INFO, "mjpeg: Adobe header found, transform=%d\n",(int)a); break;
    case JPEG_EVENT_LJIF: av_log(ctx, AV_LOG_INFO, "Pegasus lossless jpeg header found\n"); break;
    case JPEG_EVENT_UNKNOWN_COLOR: av_log(ctx, AV_LOG_ERROR, "unknown colorspace %d\n",(int)a); break;
    case JPEG_EVENT_MISMATCHED_LJIF: av_log(ctx, AV_LOG_WARNING, "Mismatching LJIF tag\n"); break;
    case JPEG_EVENT_COLR: av_log(ctx, AV_LOG_INFO, "COLR %d\n",(int)a); break;
    case JPEG_EVENT_XFRM: av_log(ctx, AV_LOG_INFO, "XFRM %d\n",(int)a); break;
    case JPEG_EVENT_JPS: av_log(ctx, AV_LOG_INFO, "_JPSJPS_\n"); break;
    case JPEG_EVENT_DUPLICATE_EXIF: av_log(ctx, AV_LOG_WARNING, "multiple EXIF\n"); break;
    case JPEG_EVENT_FAILED_EXIF: av_log(ctx, AV_LOG_WARNING, "unable to parse EXIF buffer\n"); break;
    case JPEG_EVENT_APPLE: av_log(ctx, AV_LOG_INFO, "mjpeg: Apple MJPEG-A header found\n"); break;
    case JPEG_EVENT_BAD_ICC_NAME: av_log(ctx, AV_LOG_WARNING, "Invalid ICC_PROFILE header in APP2\n"); break;
    case JPEG_EVENT_BAD_ICC_SEQUENCE: av_log(ctx, AV_LOG_WARNING, "Invalid sequence number in APP2\n"); break;
    case JPEG_EVENT_BAD_ICC_COUNT: av_log(ctx, AV_LOG_WARNING, "Invalid number of markers coded in APP2\n"); break;
    case JPEG_EVENT_CHANGED_ICC_COUNT: av_log(ctx, AV_LOG_WARNING, "Mismatch in coded number of ICC markers between markers\n"); break;
    case JPEG_EVENT_LARGE_ICC_SEQUENCE: av_log(ctx, AV_LOG_WARNING, "Mismatching sequence number and coded number of ICC markers\n"); break;
    case JPEG_EVENT_DUPLICATE_ICC: av_log(ctx, AV_LOG_WARNING, "Duplicate ICC sequence number\n"); break;
    case JPEG_EVENT_ICC_TABLE_NOMEM: av_log(ctx, AV_LOG_ERROR, "Could not allocate ICC data arrays\n"); break;
    case JPEG_EVENT_ICC_CHUNK_NOMEM: av_log(ctx, AV_LOG_ERROR, "Could not allocate ICC data buffer\n"); break;
    case JPEG_EVENT_EXCESS_ICC: av_log(ctx, AV_LOG_WARNING, "Read more ICC markers than are supposed to be coded\n"); break;
    case JPEG_EVENT_OVERRUN: av_log(ctx, AV_LOG_ERROR, "mjpeg: error, decode_app parser read over the end\n"); break;
    }
    return true;
}

bool ff_vive_jmeta_ratio(uint64_t job, uint64_t num, uint64_t den)
{
    jmeta(job)->s->avctx->sample_aspect_ratio = (AVRational){num, den};
    return true;
}

bool ff_vive_jmeta_adobe(uint64_t job, uint64_t transform)
{
    jmeta(job)->s->adobe_transform = transform;
    return true;
}

bool ff_vive_jmeta_ljif(uint64_t job, uint64_t rgb, uint64_t pegasus)
{
    MJpegDecodeContext *s = jmeta(job)->s;
    s->rgb = rgb; s->pegasus_rct = pegasus;
    return true;
}

bool ff_vive_jmeta_colr(uint64_t job, uint64_t value)
{
    jmeta(job)->s->colr = value;
    return true;
}

bool ff_vive_jmeta_xfrm(uint64_t job, uint64_t value)
{
    jmeta(job)->s->xfrm = value;
    return true;
}

bool ff_vive_jmeta_stereo_new(uint64_t job, uint64_t at, uint64_t *ok)
{
    MJpegDecodeContext *s = jmeta(job)->s;
    ff_vive_jmeta_cursor(job, at);
    av_freep(&s->stereo3d);
    s->stereo3d = av_stereo3d_alloc();
    *ok = !!s->stereo3d;
    return true;
}

bool ff_vive_jmeta_stereo_type(uint64_t job, uint64_t layout, uint64_t inverse)
{
    static const enum AVStereo3DType types[] = {
        [1]=AV_STEREO3D_2D, [2]=AV_STEREO3D_LINES, [3]=AV_STEREO3D_SIDEBYSIDE, [4]=AV_STEREO3D_TOPBOTTOM
    };
    AVStereo3D *stereo = jmeta(job)->s->stereo3d;
    if (layout) stereo->type = types[layout];
    if (inverse) stereo->flags = AV_STEREO3D_FLAG_INVERT;
    return true;
}

bool ff_vive_jmeta_exif_present(uint64_t job, uint64_t *present)
{
    *present = !!jmeta(job)->s->exif_metadata.entries;
    return true;
}

bool ff_vive_jmeta_exif(uint64_t job, uint64_t at, uint64_t length, uint64_t *parsed)
{
    MJpegDecodeContext *s = jmeta(job)->s;
    ff_vive_jmeta_cursor(job, at);
    *parsed = (int64_t)av_exif_parse_buffer(s->avctx, s->gB.buffer, length,
                                            &s->exif_metadata, AV_EXIF_TIFF_HEADER);
    return true;
}

bool ff_vive_jmeta_icc_state(uint64_t job, uint64_t *count, uint64_t *read)
{
    MJpegDecodeContext *s = jmeta(job)->s;
    *count = s->iccnum; *read = s->iccread;
    return true;
}

bool ff_vive_jmeta_icc_new(uint64_t job, uint64_t at, uint64_t count, uint64_t *ok)
{
    MJpegDecodeContext *s = jmeta(job)->s;
    ff_vive_jmeta_cursor(job, at);
    *ok = !!FF_ALLOCZ_TYPED_ARRAY(s->iccentries, count);
    return true;
}

bool ff_vive_jmeta_icc_count(uint64_t job, uint64_t count)
{
    jmeta(job)->s->iccnum = count;
    return true;
}

bool ff_vive_jmeta_icc_present(uint64_t job, uint64_t index, uint64_t *seen)
{
    *seen = !!jmeta(job)->s->iccentries[index].data;
    return true;
}

bool ff_vive_jmeta_icc_chunk(uint64_t job, uint64_t at, uint64_t length, uint64_t index, uint64_t *ok)
{
    MJpegDecodeContext *s = jmeta(job)->s;
    ICCEntry *entry = &s->iccentries[index];
    ff_vive_jmeta_cursor(job, at);
    entry->length = length;
    entry->data = av_malloc(length);
    *ok = !!entry->data;
    return !*ok || vive_mjpeg_meta_copy(s->gB.buffer, length, entry->data, length, 0);
}

bool ff_vive_jmeta_icc_done(uint64_t job, uint64_t at, uint64_t read)
{
    ff_vive_jmeta_cursor(job, at);
    jmeta(job)->s->iccread = read;
    return true;
}

bool ff_vive_jmeta_comment(uint64_t job, uint64_t at, uint64_t length, uint64_t *ok)
{
    ViveJPEGMarker *marker = jmeta(job);
    marker->comment = av_malloc(length + 1);
    *ok = !!marker->comment;
    if (!*ok) return true;
    if (!vive_mjpeg_meta_copy(marker->base + at, length, (uint8_t *)marker->comment, length + 1, 1))
        return false;
    return ff_vive_jmeta_cursor(job, at + length);
}

bool ff_vive_jmeta_log_comment(uint64_t job)
{
    ViveJPEGMarker *m = jmeta(job);
    av_log(m->s->avctx, AV_LOG_INFO, "comment: '%s'\n", m->comment);
    return true;
}

bool ff_vive_jmeta_limited(uint64_t job)
{
    jmeta(job)->s->cs_itu601 = 1;
    return true;
}

bool ff_vive_jmeta_flip(uint64_t job)
{
    jmeta(job)->s->flipped = 1;
    return true;
}

bool ff_vive_jmeta_multiscope(uint64_t job)
{
    MJpegDecodeContext *s = jmeta(job)->s;
    s->avctx->sample_aspect_ratio = (AVRational){1,2};
    s->multiscope = 2;
    return true;
}

static int mjpeg_decode_app(MJpegDecodeContext *s, int start_code)
{
    ViveJPEGMarker marker = {s, s->gB.buffer, NULL};
    uint64_t ret;
    return vive_mjpeg_meta_app(marker.base, bytestream2_get_bytes_left(&s->gB),
                               (uintptr_t)&marker, start_code, &ret) ? (int32_t)ret : AVERROR_INVALIDDATA;
}

static int mjpeg_decode_com(MJpegDecodeContext *s)
{
    ViveJPEGMarker marker = {s, s->gB.buffer, NULL};
    uint64_t ret;
    bool ok = vive_mjpeg_meta_comment(marker.base, bytestream2_get_bytes_left(&s->gB),
                                      (uintptr_t)&marker, &ret);
    av_free(marker.comment);
    return ok ? (int32_t)ret : AVERROR_INVALIDDATA;
}
