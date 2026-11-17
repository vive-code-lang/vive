/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VIDEO_HDR_LAYOUT_H
#define VIVE_FFMPEG_VIDEO_HDR_LAYOUT_H
#include "libavcodec/codec_par.h"
#include "libavcodec/packet.h"
#include "libavutil/ambient_viewing_environment.h"
#include "libavutil/mastering_display_metadata.h"
#include <vive_video_hdr.h>

enum { VHDR_MASTER, VHDR_LIGHT, VHDR_AMBIENT };
static inline enum AVPacketSideDataType vhdr_type(unsigned group)
{
    static const enum AVPacketSideDataType types[] = {
        AV_PKT_DATA_MASTERING_DISPLAY_METADATA, AV_PKT_DATA_CONTENT_LIGHT_LEVEL, AV_PKT_DATA_AMBIENT_VIEWING_ENVIRONMENT
    };
    return types[group];
}
static inline uint64_t vhdr_packet(const AVCodecParameters *par, unsigned group)
{
    const AVPacketSideData *sd = av_packet_side_data_get(par->coded_side_data, par->nb_coded_side_data, vhdr_type(group));
    return sd ? (uintptr_t)sd->data : 0;
}
static inline size_t vhdr_q_offset(unsigned group, unsigned id)
{
    if (group == VHDR_AMBIENT) {
        static const size_t ambient[] = { offsetof(AVAmbientViewingEnvironment, ambient_illuminance),
            offsetof(AVAmbientViewingEnvironment, ambient_light_x), offsetof(AVAmbientViewingEnvironment, ambient_light_y) };
        return ambient[id];
    }
    if (id < 6) return offsetof(AVMasteringDisplayMetadata, display_primaries) + id * sizeof(AVRational);
    if (id < 8) return offsetof(AVMasteringDisplayMetadata, white_point) + (id - 6) * sizeof(AVRational);
    return id == 8 ? offsetof(AVMasteringDisplayMetadata, max_luminance) : offsetof(AVMasteringDisplayMetadata, min_luminance);
}
static inline void vhdr_setq(uint64_t raw, unsigned group, unsigned id, AVRational q)
{
    AVRational *dst = (void *)((uint8_t *)(uintptr_t)raw + vhdr_q_offset(group,id));
    *dst = q;
}
static inline AVRational vhdr_q(uint64_t raw, unsigned group, unsigned id)
{
    const AVRational *src = (const void *)((const uint8_t *)(uintptr_t)raw + vhdr_q_offset(group,id));
    return *src;
}
static inline bool vhdr_getq(uint64_t raw, unsigned group, unsigned id, uint64_t *num, uint64_t *den)
{
    AVRational q = vhdr_q(raw,group,id);
    *num = (uint32_t)q.num; *den = (uint32_t)q.den;
    return true;
}
static inline bool vhdr_get_flags(uint64_t raw, uint64_t *primaries, uint64_t *luminance)
{
    const AVMasteringDisplayMetadata *m = (const void *)(uintptr_t)raw;
    *primaries = (uint32_t)m->has_primaries; *luminance = (uint32_t)m->has_luminance;
    return true;
}
static inline bool vhdr_get_light(uint64_t raw, uint64_t *cll, uint64_t *fall)
{
    const AVContentLightMetadata *m = (const void *)(uintptr_t)raw;
    *cll = m->MaxCLL; *fall = m->MaxFALL;
    return true;
}
static inline bool vhdr_set_flags(uint64_t raw, unsigned primaries, unsigned luminance)
{
    AVMasteringDisplayMetadata *m = (void *)(uintptr_t)raw;
    m->has_primaries = primaries; m->has_luminance = luminance;
    return true;
}
static inline bool vhdr_set_light(uint64_t raw, uint64_t cll, uint64_t fall)
{
    AVContentLightMetadata *m = (void *)(uintptr_t)raw;
    m->MaxCLL = cll; m->MaxFALL = fall;
    return true;
}
#endif
