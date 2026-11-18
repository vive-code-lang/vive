/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

static inline AVFormatContext *wd_format(uint64_t p) { return (AVFormatContext *)(uintptr_t)p; }
static inline AVIOContext *wd_io(uint64_t p) { return (AVIOContext *)(uintptr_t)p; }
static inline WAVDemuxContext *wd_wav(uint64_t p) { return (WAVDemuxContext *)(uintptr_t)p; }
static inline AVStream *wd_stream(uint64_t p) { return (AVStream *)(uintptr_t)p; }

bool ff_vive_wd_uint(uint64_t ptr, uint64_t format, uint64_t *value)
{
    AVIOContext *pb = wd_io(ptr);
    switch ((int64_t)format) {
    case  1: *value = avio_r8(pb);   break;
    case  2: *value = avio_rl16(pb); break;
    case  3: *value = avio_rl24(pb); break;
    case  4: *value = avio_rl32(pb); break;
    case  8: *value = avio_rl64(pb); break;
    case -4: *value = avio_rb32(pb); break;
    case -8: *value = avio_rb64(pb); break;
    default: av_unreachable("unknown RIFF integer width");
    }
    return true;
}

bool ff_vive_wd_tell(uint64_t ptr, uint64_t *at)
{
    *at = avio_tell(wd_io(ptr));
    return true;
}

bool ff_vive_wd_eof(uint64_t ptr, uint64_t *end)
{
    *end = avio_feof(wd_io(ptr));
    return true;
}

bool ff_vive_wd_size(uint64_t ptr, uint64_t *size)
{
    *size = avio_size(wd_io(ptr));
    return true;
}

bool ff_vive_wd_seekable(uint64_t ptr, uint64_t *seekable)
{
    *seekable = wd_io(ptr)->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_wd_seek(uint64_t ptr, uint64_t at, uint64_t relative, uint64_t *position)
{
    *position = avio_seek(wd_io(ptr), at, relative ? SEEK_CUR : SEEK_SET);
    return true;
}

bool ff_vive_wd_begin(uint64_t wav, uint64_t origin)
{
    wd_wav(wav)->unaligned = origin;
    wd_wav(wav)->smv_data_ofs = -1;
    return true;
}

bool ff_vive_wd_big(uint64_t wav)
{
    wd_wav(wav)->rifx = 1;
    return true;
}

bool ff_vive_wd_endian(uint64_t wav, uint64_t *big)
{
    *big = wd_wav(wav)->rifx;
    return true;
}

bool ff_vive_wd_new(uint64_t ctx, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream(wd_format(ctx), NULL);
    return true;
}

bool ff_vive_wd_tag(uint64_t ptr, uint64_t wav, uint64_t *tag, uint64_t *size)
{
    uint32_t name;
    *size = next_tag(wd_io(ptr), &name, wd_wav(wav)->rifx);
    *tag = name;
    return true;
}

bool ff_vive_wd_move_chunk(uint64_t ptr, uint64_t wav, uint64_t at, uint64_t *position)
{
    *position = wav_seek_tag(wd_wav(wav), wd_io(ptr), at, SEEK_SET);
    return true;
}

bool ff_vive_wd_end(uint64_t wav, uint64_t position)
{
    wd_wav(wav)->data_end = position;
    return true;
}

bool ff_vive_wd_context_io(uint64_t ctx, uint64_t *io)
{
    *io = (uintptr_t)wd_format(ctx)->pb;
    return true;
}

bool ff_vive_wd_log(uint64_t ctx, uint64_t kind, uint64_t a, uint64_t b)
{
    AVFormatContext *s = wd_format(ctx);
    switch (kind) {
    case 0: av_log(s, AV_LOG_ERROR, "invalid start code %s in RIFF header\n", av_fourcc2str((uint32_t)a)); break;
    case 1: av_log(s, AV_LOG_ERROR, "invalid format in RIFF header\n"); break;
    case 2: av_log(s, AV_LOG_ERROR, "negative data_size and/or sample_count in ds64: data_size = %"PRId64", sample_count = %"PRId64"\n", (int64_t)a, (int64_t)b); break;
    case 3: av_log(s, AV_LOG_WARNING, "found more than one 'fmt ' tag\n"); break;
    case 4: av_log(s, AV_LOG_WARNING, "found more than one 'XMA2' tag\n"); break;
    case 5: av_log(s, AV_LOG_ERROR, "found no 'fmt ' tag before the 'data' tag\n"); break;
    case 6: av_log(s, AV_LOG_WARNING, "Ignoring maximum wav data size, file may be invalid\n"); break;
    case 7: av_log(s, AV_LOG_ERROR, "found no 'fmt ' tag before the 'SMV0' tag\n"); break;
    case 8: av_log(s, AV_LOG_DEBUG, "Found SMV data\n"); break;
    case 9: av_log(s, AV_LOG_ERROR, "Could not allocate extradata.\n"); break;
    case 10: av_log(s, AV_LOG_ERROR, "too many frames per jpeg\n"); break;
    case 11: av_log(s, AV_LOG_ERROR, "too short LIST tag\n"); break;
    case 12: av_log(s, AV_LOG_ERROR, "no 'fmt ' or 'XMA2' tag found\n"); break;
    case 13: av_log(s, AV_LOG_ERROR, "no 'data' tag found\n"); break;
    case 14: av_log(s, AV_LOG_WARNING, "Data size %"PRId64" is too large\n", (int64_t)a); break;
    case 15: av_log(s, AV_LOG_WARNING, "ignoring wrong sample_count %"PRId64"\n", (int64_t)a); break;
    case 16: av_log(s, AV_LOG_ERROR, "Unknown SMV version found\n"); break;
    }
    return true;
}

#include "stream_host.h"
#include "metadata_host.h"

static int wav_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_wav_demux_probe(p->buf, FFMAX(p->buf_size, 0), AVPROBE_SCORE_MAX, &score) ? (int)score : 0;
}

static int wav_parse_fmt_tag(AVFormatContext *s, int64_t size, AVStream *st)
{
    const WAVDemuxContext *wav = s->priv_data;
    uint64_t rc;
    return vive_wav_demux_format((uintptr_t)s, (uintptr_t)s->pb, (uintptr_t)st, size, wav->rifx, &rc)
           ? (int)rc : AVERROR_INVALIDDATA;
}

static int wav_parse_xma2_tag(AVFormatContext *s, int64_t size, AVStream *st)
{
    uint64_t rc;
    return vive_wav_demux_xma2((uintptr_t)s, (uintptr_t)s->pb, (uintptr_t)st, size, AVERROR_INVALIDDATA, &rc)
           ? (int)rc : AVERROR_INVALIDDATA;
}

static int wav_parse_bext_tag(AVFormatContext *s, int64_t size)
{
    uint8_t work[257];
    uint64_t rc;
    return vive_wav_demux_bext((uintptr_t)s, size, AVERROR(ENOMEM), work, sizeof(work), &rc)
           ? (int)rc : AVERROR_INVALIDDATA;
}

bool ff_vive_wd_format(uint64_t ctx, uint64_t st, uint64_t size, uint64_t *rc)
{
    *rc = wav_parse_fmt_tag(wd_format(ctx), size, wd_stream(st));
    return true;
}

bool ff_vive_wd_xma2(uint64_t ctx, uint64_t st, uint64_t size, uint64_t *rc)
{
    *rc = wav_parse_xma2_tag(wd_format(ctx), size, wd_stream(st));
    return true;
}

bool ff_vive_wd_bext(uint64_t ctx, uint64_t size, uint64_t *rc)
{
    *rc = wav_parse_bext_tag(wd_format(ctx), size);
    return true;
}

static int wav_read_header(AVFormatContext *s)
{
    uint8_t label[512];
    uint64_t rc;
    return vive_wav_demux_header((uintptr_t)s, (uintptr_t)s->pb, (uintptr_t)s->priv_data,
                                 AVERROR_INVALIDDATA, AVERROR(ENOMEM), label, sizeof(label), &rc)
           ? (int)rc : AVERROR_INVALIDDATA;
}
