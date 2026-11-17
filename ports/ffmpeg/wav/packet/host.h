/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wav_packet_exports.h"

bool ff_vive_smv_enter(uint64_t io, uint64_t target, uint64_t *origin, uint64_t *moved)
{
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    *origin = avio_tell(pb);
    *moved = avio_seek(pb, (int64_t)target, SEEK_SET) >= 0;
    return true;
}

bool ff_vive_smv_restore(uint64_t io, uint64_t origin)
{
    avio_seek((AVIOContext *)(uintptr_t)io, (int64_t)origin, SEEK_SET);
    return true;
}

bool ff_vive_smv_size(uint64_t io, uint64_t *size)
{
    *size = avio_rl24((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_smv_read(uint64_t ctx, uint64_t packet, uint64_t size, uint64_t pts,
                      uint64_t duration, uint64_t following, uint64_t *status)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)ctx;
    WAVDemuxContext *wav = s->priv_data;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    int ret = av_get_packet(s->pb, pkt, size);
    if (ret >= 0) {
        pkt->pos -= 3;
        pkt->pts = (int64_t)pts;
        pkt->duration = duration;
        wav->smv_block = (int32_t)following;
        pkt->stream_index = wav->vst->index;
    }
    *status = (uint32_t)ret;
    return true;
}


static inline AVFormatContext *wav_job(uint64_t h)
{
    return (AVFormatContext *)(uintptr_t)h;
}

bool ff_vive_wav_tracks(uint64_t h, uint64_t *burst, uint64_t *offset, uint64_t *given,
                        uint64_t *audio_eof, uint64_t *video_eof)
{
    WAVDemuxContext *w = wav_job(h)->priv_data;
    *burst = CONFIG_SPDIF_DEMUXER ? w->spdif : 0;
    *offset = w->smv_data_ofs;
    *given = w->smv_given_first;
    *audio_eof = w->audio_eof;
    *video_eof = w->smv_eof;
    return true;
}

bool ff_vive_wav_clocks(uint64_t h, uint64_t *audio, uint64_t *an, uint64_t *ad,
                        uint64_t *video, uint64_t *vn, uint64_t *vd)
{
    AVFormatContext *s = wav_job(h);
    WAVDemuxContext *w = s->priv_data;
    AVStream *a = s->streams[0], *v = w->vst;
    *audio = ffstream(a)->cur_dts;
    *an = a->time_base.num; *ad = a->time_base.den;
    *video = ffstream(v)->cur_dts;
    *vn = v->time_base.num; *vd = v->time_base.den;
    return true;
}

bool ff_vive_wav_smv_state(uint64_t h, uint64_t which, uint64_t value)
{
    WAVDemuxContext *w = wav_job(h)->priv_data;
    if (which == 0) {
        w->smv_given_first = 1;
        w->smv_last_stream = value;
    } else if (which == 1)
        w->audio_eof = value;
    else
        w->smv_eof = value;
    return true;
}

bool ff_vive_wav_video_shape(uint64_t h, uint64_t *block, uint64_t *size, uint64_t *frames)
{
    WAVDemuxContext *w = wav_job(h)->priv_data;
    *block = w->smv_block;
    *size = w->smv_block_size;
    *frames = w->smv_frames_per_jpeg;
    return true;
}

bool ff_vive_wav_burst(uint64_t h, uint64_t raw, uint64_t *status)
{
#if CONFIG_SPDIF_DEMUXER
    *status = (uint32_t)ff_spdif_read_packet(wav_job(h), (AVPacket *)(uintptr_t)raw);
    return true;
#else
    return false;
#endif
}

bool ff_vive_wav_packet_state(uint64_t h, uint64_t *end, uint64_t *ignore, uint64_t *is_w64,
                              uint64_t *unaligned, uint64_t *limit, uint64_t *align)
{
    AVFormatContext *s = wav_job(h);
    WAVDemuxContext *w = s->priv_data;
    *end = w->data_end;
    *ignore = w->ignore_length;
    *is_w64 = CONFIG_W64_DEMUXER && w->w64;
    *unaligned = w->unaligned;
    *limit = w->max_size;
    *align = (uint32_t)s->streams[0]->codecpar->block_align;
    return true;
}

bool ff_vive_wav_packet_pos(uint64_t io, uint64_t *pos)
{
    *pos = avio_tell((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_wav_packet_eof(uint64_t io, uint64_t *eof)
{
    *eof = avio_feof((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_wav_next_guid(uint64_t io, uint64_t *size, uint64_t *data, uint64_t *read)
{
    uint8_t guid[16];
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    int n = avio_read(pb, guid, sizeof(guid));
    *read = n;
#if CONFIG_W64_DEMUXER
    *data = n == 16 && !memcmp(guid, ff_w64_guid_data, 16);
#else
    *data = 0;
#endif
    *size = n == 16 ? avio_rl64(pb) : 0;
    return true;
}

bool ff_vive_wav_next_riff(uint64_t h, uint64_t *tag, uint64_t *size)
{
    AVFormatContext *s = wav_job(h);
    WAVDemuxContext *w = s->priv_data;
    *tag = avio_rl32(s->pb);
    *size = w->rifx ? avio_rb32(s->pb) : avio_rl32(s->pb);
    return true;
}

bool ff_vive_wav_packet_skip(uint64_t io, uint64_t size)
{
    avio_skip((AVIOContext *)(uintptr_t)io, size);
    return true;
}

bool ff_vive_wav_packet_end(uint64_t h, uint64_t value)
{
    WAVDemuxContext *w = wav_job(h)->priv_data;
    w->data_end = value;
    return true;
}

bool ff_vive_wav_geometry(uint64_t h, uint64_t *index, uint64_t *offset, uint64_t *frame_samples,
                          uint64_t *block, uint64_t *an, uint64_t *ad, uint64_t *vn, uint64_t *vd)
{
    AVFormatContext *s = wav_job(h);
    WAVDemuxContext *w = s->priv_data;
    AVStream *a = s->streams[0], *v = w->vst;
    *index = v ? v->index : -1;
    *offset = w->smv_data_ofs;
    *frame_samples = w->smv_frames_per_jpeg;
    *block = w->smv_block;
    *an = a->time_base.num; *ad = a->time_base.den;
    *vn = v ? v->time_base.num : 0; *vd = v ? v->time_base.den : 1;
    return true;
}

bool ff_vive_wav_set_block(uint64_t h, uint64_t value)
{
    WAVDemuxContext *w = wav_job(h)->priv_data;
    w->smv_block = (int32_t)value;
    return true;
}

bool ff_vive_wav_seek_ids(uint64_t h, uint64_t *codec, uint64_t *mp2, uint64_t *mp3, uint64_t *ac3,
                          uint64_t *dts, uint64_t *xma2)
{
    *codec = wav_job(h)->streams[0]->codecpar->codec_id;
    *mp2 = AV_CODEC_ID_MP2; *mp3 = AV_CODEC_ID_MP3; *ac3 = AV_CODEC_ID_AC3;
    *dts = AV_CODEC_ID_DTS; *xma2 = AV_CODEC_ID_XMA2;
    return true;
}

bool ff_vive_wav_pcm_seek(uint64_t h, uint64_t time, uint64_t flags, uint64_t *status)
{
    *status = (uint32_t)ff_pcm_read_seek(wav_job(h), 0, (int64_t)time, (int)flags);
    return true;
}

static int wav_read_packet(AVFormatContext *s, AVPacket *p)
{
    uint64_t status;
    return vive_wav_registered_packet((uintptr_t)s, (uintptr_t)s->pb, (uintptr_t)p, (uint32_t)AVERROR_EOF,
                                      (uint32_t)AVERROR_INVALIDDATA, &status) ? (int32_t)status : AVERROR_EXTERNAL;
}

static int wav_read_seek(AVFormatContext *s, int index, int64_t ts, int flags)
{
    uint64_t status;
    return vive_wav_registered_seek((uintptr_t)s, index, ts, flags, (uint32_t)AVERROR(EINVAL), &status)
           ? (int32_t)status : AVERROR_EXTERNAL;
}
