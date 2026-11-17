/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFPROBE_VIVE_SIDEDATA_ADAPTER_H
#define FFPROBE_VIVE_SIDEDATA_ADAPTER_H
#include <sidedata_events_adapter.h>
#include <sidedata_fields.h>
#include <sidedata_hdr_adapter.h>
#include <sidedata_dovi_grain_adapter.h>

/* Packet and frame side data use independent public enums. Common report
 * classes share a Surface handler; everything else still prints its name. */
static unsigned ff_side_packet_class(enum AVPacketSideDataType type)
{
    switch (type) {
    case AV_PKT_DATA_DISPLAYMATRIX: return 1;
    case AV_PKT_DATA_STEREO3D: return 2;
    case AV_PKT_DATA_SPHERICAL: return 3;
    case AV_PKT_DATA_SKIP_SAMPLES: return 4;
    case AV_PKT_DATA_MASTERING_DISPLAY_METADATA: return 5;
    case AV_PKT_DATA_CONTENT_LIGHT_LEVEL: return 6;
    case AV_PKT_DATA_AMBIENT_VIEWING_ENVIRONMENT: return 7;
    case AV_PKT_DATA_DYNAMIC_HDR10_PLUS: return 8;
    case AV_PKT_DATA_DOVI_CONF: return 9;
    case AV_PKT_DATA_AUDIO_SERVICE_TYPE: return 10;
    case AV_PKT_DATA_MPEGTS_STREAM_ID: return 11;
    case AV_PKT_DATA_CPB_PROPERTIES: return 12;
    case AV_PKT_DATA_WEBVTT_IDENTIFIER: case AV_PKT_DATA_WEBVTT_SETTINGS: return 13;
    case AV_PKT_DATA_FRAME_CROPPING: return 14;
    case AV_PKT_DATA_AFD: return 15;
    case AV_PKT_DATA_EXIF: return 16;
    case AV_PKT_DATA_MATROSKA_BLOCKADDITIONAL: return 17;
    default: return 0;
    }
}

static unsigned ff_side_frame_class(enum AVFrameSideDataType type)
{
    switch (type) {
    case AV_FRAME_DATA_DISPLAYMATRIX: return 1;
    case AV_FRAME_DATA_MASTERING_DISPLAY_METADATA: return 5;
    case AV_FRAME_DATA_CONTENT_LIGHT_LEVEL: return 6;
    case AV_FRAME_DATA_AMBIENT_VIEWING_ENVIRONMENT: return 7;
    case AV_FRAME_DATA_DYNAMIC_HDR_PLUS: return 8;
    case AV_FRAME_DATA_AFD: return 15;
    case AV_FRAME_DATA_EXIF: return 16;
    case AV_FRAME_DATA_GOP_TIMECODE: return 18;
    case AV_FRAME_DATA_S12M_TIMECODE: return 19;
    case AV_FRAME_DATA_ICC_PROFILE: return 20;
    case AV_FRAME_DATA_DOVI_METADATA: return 21;
    case AV_FRAME_DATA_DYNAMIC_HDR_VIVID: return 22;
    case AV_FRAME_DATA_FILM_GRAIN_PARAMS: return 23;
    case AV_FRAME_DATA_VIEW_ID: return 24;
    default: return 0;
    }
}

bool ff_vive_side_rotation(uint64_t data, uint64_t *bits)
{
    double angle = av_display_rotation_get((const int32_t *)(uintptr_t)data);
    memcpy(bits,&angle,sizeof(angle)); return true;
}
bool ff_vive_side_truncated(uint64_t bits, uint64_t *value)
{
    double angle; memcpy(&angle,&bits,sizeof(angle));
    *value = (int64_t)angle; return true;
}
bool ff_vive_side_bounds(uint64_t job, uint64_t data, uint64_t *left, uint64_t *top, uint64_t *right, uint64_t *bottom)
{
    const AVCodecParameters *p = ff_side(job)->par;
    size_t l,t,r,b;
    av_spherical_tile_bounds((const AVSphericalMapping *)(uintptr_t)data, p->width, p->height, &l,&t,&r,&b);
    *left=l; *top=t; *right=r; *bottom=b; return true;
}
bool ff_vive_side_service(uint64_t data, uint64_t *service)
{ *service = *(const enum AVAudioServiceType *)(uintptr_t)data; return true; }

bool ff_vive_side_dump(uint64_t out, const uint8_t *key, size_t n, const uint8_t *bytes, size_t size)
{ avtext_print_data((AVTextFormatContext *)(uintptr_t)out, (const char *)key, bytes, size); return true; }
bool ff_vive_side_hash(uint64_t out, const uint8_t *key, size_t n, const uint8_t *bytes, size_t size)
{ avtext_print_data_hash((AVTextFormatContext *)(uintptr_t)out, (const char *)key, bytes, size); return true; }

bool ff_vive_side_frame_data(uint64_t frame, uint64_t i, uint64_t *side, uint64_t *data,
                             uint64_t *size, uint64_t *kind, uint64_t *name)
{
    const AVFrameSideData *sd = ((const AVFrame *)(uintptr_t)frame)->side_data[i];
    *side = (uintptr_t)sd; *data = (uintptr_t)sd->data; *size = sd->size;
    *kind = ff_side_frame_class(sd->type); *name = (uintptr_t)av_frame_side_data_name(sd->type);
    return true;
}
bool ff_vive_side_mpeg_tc(uint64_t job, uint64_t value, uint64_t *name)
{
    FFViveSide *p = ff_side(job);
    *name = (uintptr_t)av_timecode_make_mpeg_tc_string(p->timecode, value);
    return true;
}
bool ff_vive_side_smpte_tc(uint64_t job, uint64_t value, uint64_t *name)
{
    FFViveSide *p = ff_side(job);
    *name = (uintptr_t)av_timecode_make_smpte_tc_string2(p->timecode, p->stream->avg_frame_rate, value, 0, 0);
    return true;
}
bool ff_vive_side_icc(uint64_t side, uint64_t *key, uint64_t *value)
{
    const AVFrameSideData *sd = (const AVFrameSideData *)(uintptr_t)side;
    const AVDictionaryEntry *entry = av_dict_get(sd->metadata, "name", NULL, AV_DICT_MATCH_CASE);
    *key = entry ? (uintptr_t)entry->key : 0; *value = entry ? (uintptr_t)entry->value : 0; return true;
}
bool ff_vive_side_literal_pair(uint64_t out, uint64_t key, uint64_t value)
{
    avtext_print_string((AVTextFormatContext *)(uintptr_t)out, (const char *)(uintptr_t)key,(const char *)(uintptr_t)value,0);
    return true;
}

static void ff_vive_packet_side_data(AVTextFormatContext *out, AVCodecParameters *par, const AVPacketSideData *sd, SectionID section)
{
    FFViveSide p = {.out=out, .par=par, .packet_section=section};
    av_bprint_init(&p.buf, 1, AV_BPRINT_SIZE_UNLIMITED);
    av_assert0(vive_ffprobe_side_packet((uintptr_t)&p, (uintptr_t)out, (uintptr_t)sd, (uintptr_t)sd->data,
                                      sd->data, sd->size, ff_side_packet_class(sd->type),
                                      (uintptr_t)av_packet_side_data_name(sd->type), do_show_data));
    av_bprint_finalize(&p.buf,NULL);
}

static void ff_vive_frame_side_data(AVTextFormatContext *out, const AVFrame *frame, const AVStream *stream)
{
    FFViveSide p = {.out=out, .stream=stream};
    av_bprint_init(&p.buf, 1, AV_BPRINT_SIZE_UNLIMITED);
    av_assert0(vive_ffprobe_side_frames((uintptr_t)&p, (uintptr_t)out, (uintptr_t)frame, frame->nb_side_data));
    av_bprint_finalize(&p.buf,NULL);
}
#endif
