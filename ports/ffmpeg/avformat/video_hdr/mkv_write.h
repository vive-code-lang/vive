/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <video_hdr/layout.h>
#include "libavutil/intfloat.h"

typedef struct FFMkvHDRWrite { EbmlWriter *wr; const AVCodecParameters *par; } FFMkvHDRWrite;
static FFMkvHDRWrite *vhdr_kw(uint64_t raw) { return (FFMkvHDRWrite *)(uintptr_t)raw; }
bool ff_vive_vhdr_mkv_uint(uint64_t job, uint64_t id, uint64_t word)
{
    ebml_writer_add_uint(vhdr_kw(job)->wr,id,word);
    return true;
}
bool ff_vive_vhdr_mkv_float(uint64_t job, uint64_t id, uint64_t bits)
{
    ebml_writer_add_float(vhdr_kw(job)->wr,id,av_int2double(bits));
    return true;
}
bool ff_vive_vhdr_mkv_element(uint64_t job, uint64_t open)
{
    EbmlWriter *wr = vhdr_kw(job)->wr;
    if (open) ebml_writer_open_master(wr,MATROSKA_ID_VIDEOCOLORMASTERINGMETA);
    else ebml_writer_close_or_discard_master(wr);
    return true;
}
bool ff_vive_vhdr_mkv_location(uint64_t location, uint64_t *x, uint64_t *y)
{
    int xpos,ypos;
    av_chroma_location_enum_to_pos(&xpos,&ypos,location);
    *x = (uint32_t)xpos; *y = (uint32_t)ypos;
    return true;
}
bool ff_vive_vhdr_mkv_packet(uint64_t job, uint64_t group, uint64_t *raw)
{
    *raw = vhdr_packet(vhdr_kw(job)->par,group);
    return true;
}
bool ff_vive_vhdr_mkv_flags(uint64_t raw, uint64_t *primaries, uint64_t *luminance)
{
    return vhdr_get_flags(raw,primaries,luminance);
}
bool ff_vive_vhdr_mkv_light(uint64_t raw, uint64_t *cll, uint64_t *fall) { return vhdr_get_light(raw,cll,fall); }
bool ff_vive_vhdr_mkv_getq(uint64_t raw, uint64_t id, uint64_t *num, uint64_t *den) { return vhdr_getq(raw,VHDR_MASTER,id,num,den); }
static void mkv_write_video_color(EbmlWriter *wr, const AVStream *st, const AVCodecParameters *p)
{
    FFMkvHDRWrite job = { wr,p };
    ebml_writer_open_master(wr,MATROSKA_ID_VIDEOCOLOR);
    vive_mkv_hdr_write((uintptr_t)&job,(unsigned)p->color_trc,(unsigned)p->color_space,(unsigned)p->color_primaries,
                       (unsigned)p->color_range,(unsigned)p->chroma_location,AVCOL_TRC_NB,AVCOL_SPC_NB,AVCOL_PRI_NB,
                       AVCOL_RANGE_NB,AVCHROMA_LOC_TOP);
    ebml_writer_close_or_discard_master(wr);
}
