/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mux_abi.h"
#include "bext_host.h"
#include "peak_host.h"

typedef struct WavMuxCall {
    AVFormatContext *s;
    WAVMuxContext *wav;
    AVIOContext *pb;
    AVPacket *pkt;
} WavMuxCall;

static WavMuxCall *wm_call(uint64_t job) { return (WavMuxCall *)(uintptr_t)job; }

bool ff_vive_wm_peak(uint64_t job, uint64_t *mode)
{
    *mode = wm_call(job)->wav->write_peak;
    return true;
}

bool ff_vive_wm_rf64(uint64_t job, uint64_t *mode)
{
    *mode = wm_call(job)->wav->rf64;
    return true;
}

bool ff_vive_wm_bext(uint64_t job, uint64_t *enabled)
{
    *enabled = wm_call(job)->wav->write_bext;
    return true;
}

bool ff_vive_wm_context(uint64_t job, uint64_t *ctx)
{
    *ctx = (uintptr_t)wm_call(job)->s;
    return true;
}

bool ff_vive_wm_stream(uint64_t job, uint64_t *tag, uint64_t *rate)
{
    const AVCodecParameters *par = wm_call(job)->s->streams[0]->codecpar;
    *tag = par->codec_tag;
    *rate = par->sample_rate;
    return true;
}

bool ff_vive_wm_seekable(uint64_t job, uint64_t *enabled)
{
    *enabled = wm_call(job)->s->pb->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_wm_put32(uint64_t job, uint64_t value)
{
    avio_wl32(wm_call(job)->pb, value);
    return true;
}

bool ff_vive_wm_put64(uint64_t job, uint64_t value)
{
    avio_wl64(wm_call(job)->pb, value);
    return true;
}

bool ff_vive_wm_zero(uint64_t job, uint64_t size)
{
    ffio_fill(wm_call(job)->pb, 0, size);
    return true;
}

bool ff_vive_wm_tell(uint64_t job, uint64_t *pos)
{
    *pos = avio_tell(wm_call(job)->pb);
    return true;
}

bool ff_vive_wm_seek(uint64_t job, uint64_t pos)
{
    avio_seek(wm_call(job)->pb, pos, SEEK_SET);
    return true;
}

bool ff_vive_wm_end(uint64_t job, uint64_t position)
{
    ff_end_tag(wm_call(job)->pb, position);
    return true;
}

bool ff_vive_wm_write_format(uint64_t job, uint64_t *result)
{
    WavMuxCall *call = wm_call(job);
    *result = ff_put_wav_header(call->s, call->pb, call->s->streams[0]->codecpar, 0);
    return true;
}

bool ff_vive_wm_unsupported(uint64_t job)
{
    AVFormatContext *s = wm_call(job)->s;
    av_log(s, AV_LOG_ERROR, "Codec %s not supported in WAVE format\n",
           avcodec_get_name(s->streams[0]->codecpar->codec_id));
    return true;
}

bool ff_vive_wm_set_ds64(uint64_t job, uint64_t position)
{
    wm_call(job)->wav->ds64 = position;
    return true;
}

bool ff_vive_wm_set_fact(uint64_t job, uint64_t position)
{
    wm_call(job)->wav->fact_pos = position;
    return true;
}

bool ff_vive_wm_set_data(uint64_t job, uint64_t position)
{
    wm_call(job)->wav->data = position;
    return true;
}

bool ff_vive_wm_timebase(uint64_t job, uint64_t bits, uint64_t num, uint64_t den)
{
    avpriv_set_pts_info(wm_call(job)->s->streams[0], bits, num, den);
    return true;
}

bool ff_vive_wm_clocks(uint64_t job, uint64_t *low, uint64_t *high, uint64_t *last)
{
    WAVMuxContext *wav = wm_call(job)->wav;
    *low = wav->minpts;
    *high = wav->maxpts;
    *last = wav->last_duration;
    return true;
}

bool ff_vive_wm_set_clocks(uint64_t job, uint64_t low, uint64_t high, uint64_t last)
{
    WAVMuxContext *wav = wm_call(job)->wav;
    wav->minpts = low;
    wav->maxpts = high;
    wav->last_duration = last;
    return true;
}

bool ff_vive_wm_info(uint64_t job)
{
    ff_riff_write_info(wm_call(job)->s);
    return true;
}

bool ff_vive_wm_init_peak(uint64_t job, uint64_t *result)
{
    *result = peak_init_writer(wm_call(job)->s);
    return true;
}

bool ff_vive_wm_scan_peak(uint64_t job, uint64_t *result)
{
    WavMuxCall *call = wm_call(job);
    *result = peak_scan_packet(call->s, call->pkt);
    return true;
}

bool ff_vive_wm_have_peak(uint64_t job, uint64_t *present)
{
    *present = !!wm_call(job)->wav->peak_output;
    return true;
}

bool ff_vive_wm_finish_peak(uint64_t job, uint64_t *result)
{
    *result = peak_write_chunk(wm_call(job)->s);
    return true;
}

bool ff_vive_wm_write_payload(uint64_t job)
{
    WavMuxCall *call = wm_call(job);
    avio_write(call->pb, call->pkt->data, call->pkt->size);
    return true;
}

bool ff_vive_wm_pkt_time(uint64_t job, uint64_t *pts, uint64_t *duration)
{
    AVPacket *pkt = wm_call(job)->pkt;
    *pts = pkt->pts;
    *duration = pkt->duration;
    return true;
}

bool ff_vive_wm_no_pts(uint64_t job)
{
    av_log(wm_call(job)->s, AV_LOG_ERROR, "wav_write_packet: NOPTS\n");
    return true;
}

bool ff_vive_wm_data(uint64_t job, uint64_t *at)
{
    *at = wm_call(job)->wav->data;
    return true;
}

bool ff_vive_wm_ds(uint64_t job, uint64_t *at)
{
    *at = wm_call(job)->wav->ds64;
    return true;
}

bool ff_vive_wm_fact(uint64_t job, uint64_t *at)
{
    *at = wm_call(job)->wav->fact_pos;
    return true;
}

bool ff_vive_wm_timeline(uint64_t job, uint64_t *num, uint64_t *den, uint64_t *rate)
{
    const AVStream *st = wm_call(job)->s->streams[0];
    *num = st->time_base.num;
    *den = st->time_base.den;
    *rate = st->codecpar->sample_rate;
    return true;
}

bool ff_vive_wm_oversized(uint64_t job, uint64_t length)
{
    av_log(wm_call(job)->s, AV_LOG_ERROR, "Filesize %"PRId64" invalid for wav, output file will be broken\n",
           (int64_t)length);
    return true;
}

bool ff_vive_wm_start(uint64_t job, const uint8_t *tag, size_t len, uint64_t *position)
{
    *position = ff_start_tag(wm_call(job)->pb, (const char *)tag);
    return true;
}

static int wav_write_header(AVFormatContext *s)
{
    WavMuxCall call = { s, s->priv_data, s->pb, NULL };
    uint64_t result;
    return vive_wav_mux_header((uintptr_t)&call, AVERROR(ENOSYS), &result) ? (int)result : AVERROR_INVALIDDATA;
}

static int wav_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    WavMuxCall call = { s, s->priv_data, s->pb, pkt };
    uint64_t result;
    return vive_wav_mux_packet((uintptr_t)&call, &result) ? (int)result : AVERROR_INVALIDDATA;
}

static int wav_write_trailer(AVFormatContext *s)
{
    WavMuxCall call = { s, s->priv_data, s->pb, NULL };
    uint64_t result;
    return vive_wav_mux_trailer((uintptr_t)&call, &result) ? (int)result : AVERROR_INVALIDDATA;
}
