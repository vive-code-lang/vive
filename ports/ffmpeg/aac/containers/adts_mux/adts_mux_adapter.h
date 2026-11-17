/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_adts_mux.h>

typedef struct ADTSMuxIO {
    AVFormatContext *format;
    AVPacket *packet;
    const uint8_t *side;
    size_t side_size;
    int error;
    uint8_t header[ADTS_HEADER_SIZE];
} ADTSMuxIO;

static ADTSMuxIO *adts_io(uint64_t h) { return (ADTSMuxIO *)(uintptr_t)h; }
static ADTSContext *adts_state(uint64_t h) { return adts_io(h)->format->priv_data; }

bool ff_admux_fields(uint64_t h, uint64_t profile, uint64_t rate, uint64_t layout)
{
    ADTSContext *s = adts_state(h);
    s->objecttype = (int)profile;
    s->sample_rate_index = rate;
    s->channel_conf = layout;
    return true;
}

bool ff_admux_enable(uint64_t h)
{
    adts_state(h)->write_adts = 1;
    return true;
}

bool ff_admux_queue(uint64_t h, uint64_t size)
{
    adts_state(h)->pce_size = size;
    return true;
}

bool ff_admux_store(uint64_t h)
{
    ADTSMuxIO *j = adts_io(h);
    AVCodecParameters *par = j->format->streams[0]->codecpar;
    int ret = ff_alloc_extradata(par, j->side_size);
    if (ret < 0) {
        j->error = ret;
        return false;
    }
    memcpy(par->extradata, j->side, j->side_size);
    return true;
}

bool ff_admux_state(uint64_t h, uint64_t *configured, uint64_t *profile, uint64_t *rate,
                    uint64_t *layout, uint64_t *mpeg2, uint64_t *pce)
{
    ADTSContext *s = adts_state(h);
    *configured = s->write_adts;
    *profile = s->objecttype;
    *rate = s->sample_rate_index;
    *layout = s->channel_conf;
    *mpeg2 = s->mpeg_id;
    *pce = s->pce_size;
    return true;
}

bool ff_admux_header(uint64_t h)
{
    ADTSMuxIO *j = adts_io(h);
    avio_write(j->format->pb, j->header, sizeof(j->header));
    return true;
}

bool ff_admux_pce(uint64_t h, uint64_t size)
{
    avio_write(adts_io(h)->format->pb, adts_state(h)->pce_data, size);
    return true;
}

bool ff_admux_packet(uint64_t h)
{
    ADTSMuxIO *j = adts_io(h);
    avio_write(j->format->pb, j->packet->data, j->packet->size);
    return true;
}

bool ff_admux_id3(uint64_t h)
{
    ff_id3v2_write_simple(adts_io(h)->format, 4, ID3v2_DEFAULT_MAGIC);
    return true;
}

bool ff_admux_ape(uint64_t h)
{
    ff_ape_write_tag(adts_io(h)->format);
    return true;
}

bool ff_admux_error(uint64_t h, uint64_t reason, uint64_t detail)
{
    AVFormatContext *format = adts_io(h)->format;
    switch (reason) {
    case 2: av_log(format, AV_LOG_ERROR, "Invalid chan_config %u\n", (unsigned)detail); break;
    case 3: av_log(format, AV_LOG_ERROR, "Invalid sample rate %d\n", (int32_t)detail); break;
    case 4: av_log(format, AV_LOG_ERROR, "MPEG-4 AOT %u is not allowed in ADTS\n", (unsigned)detail); break;
    case 5: av_log(format, AV_LOG_ERROR, "Escape sample rate index illegal in ADTS\n"); break;
    case 6: av_log(format, AV_LOG_ERROR, "960/120 MDCT window is not allowed in ADTS\n"); break;
    case 7: av_log(format, AV_LOG_ERROR, "Scalable configurations are not allowed in ADTS\n"); break;
    case 8: av_log(format, AV_LOG_ERROR, "Extension flag is not allowed in ADTS\n"); break;
    case 9: av_log(format, AV_LOG_ERROR, "frame size too large: %u (max %d)\n", (unsigned)detail, ADTS_MAX_FRAME_BYTES); break;
    case 10: av_log(format, AV_LOG_ERROR, "Channel configuration %u does not fit in ADTS\n", (unsigned)detail); break;
    }
    return false;
}

static int adts_init(AVFormatContext *s)
{
    ADTSContext *a = s->priv_data;
    AVCodecParameters *par = s->streams[0]->codecpar;
    ADTSMuxIO j = { .format = s, .error = AVERROR_INVALIDDATA };
    return vive_adts_mux_init((uintptr_t)&j, par->extradata, FFMAX(par->extradata_size, 0),
                              a->pce_data, sizeof(a->pce_data)) ? 0 : j.error;
}

static int adts_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    ADTSContext *a = s->priv_data;
    ADTSMuxIO j = { .format = s, .packet = pkt, .error = AVERROR_INVALIDDATA };
    j.side = av_packet_get_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, &j.side_size);
    return vive_adts_mux_packet((uintptr_t)&j, pkt->size, !!s->streams[0]->codecpar->extradata_size,
                                j.side, j.side_size, a->pce_data, sizeof(a->pce_data),
                                j.header, sizeof(j.header)) ? 0 : j.error;
}

static int adts_write_header(AVFormatContext *s)
{
    ADTSMuxIO j = { .format = s };
    vive_adts_mux_tags((uintptr_t)&j, ((ADTSContext *)s->priv_data)->id3v2tag, 0);
    return 0;
}

static int adts_write_trailer(AVFormatContext *s)
{
    ADTSMuxIO j = { .format = s };
    vive_adts_mux_tags((uintptr_t)&j, ((ADTSContext *)s->priv_data)->apetag, 1);
    return 0;
}
