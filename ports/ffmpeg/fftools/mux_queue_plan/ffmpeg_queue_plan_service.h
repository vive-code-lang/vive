/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_mux_queue_plan.h"

static Muxer *ffqp_mux(uint64_t w) { return (Muxer *)(uintptr_t)w; }
static MuxStream *ffqp_ms(uint64_t w, uint64_t i) { return ms_from_ost(ffqp_mux(w)->of.streams[i]); }
bool ffqp_count(uint64_t j,uint64_t *n) { *n=ffqp_mux(j)->fc->nb_streams; return true; }
bool ffqp_clear(uint64_t j,uint64_t i) { ffqp_ms(j,i)->sq_idx_mux=-1;return true; }
bool ffqp_fields(uint64_t j,uint64_t i,uint64_t *kind,uint64_t *enc,uint64_t *variable,uint64_t *maximum)
{
    MuxStream *ms=ffqp_ms(j,i);
    const OutputStream *s=&ms->ost;
    *kind=(int64_t)s->type;
    *enc=!!s->enc;
    *variable=s->enc && s->type==AVMEDIA_TYPE_AUDIO && (s->enc->enc_ctx->codec->capabilities&AV_CODEC_CAP_VARIABLE_FRAME_SIZE);
    *maximum=ms->max_frames;
    return true;
}
bool ffqp_enc_queue(uint64_t j,uint64_t capacity,uint64_t *index)
{
    Muxer *m=ffqp_mux(j);
    *index=(int64_t)sch_add_sq_enc(m->sch,capacity,m);return true;
}
bool ffqp_encoder(uint64_t j,uint64_t queue,uint64_t i,uint64_t limit,uint64_t maximum,uint64_t *status)
{
    Muxer *m=ffqp_mux(j);MuxStream *ms=ffqp_ms(j,i);
    *status=(int64_t)sch_sq_add_enc(m->sch,(int)queue,ms->sch_idx_enc,(int)limit,maximum);return true;
}
bool ffqp_mux_queue(uint64_t j,uint64_t capacity,uint64_t *ready)
{
    Muxer *m=ffqp_mux(j);m->sq_mux=sq_alloc(SYNC_QUEUE_PACKETS,capacity,m);*ready=!!m->sq_mux;return true;
}
bool ffqp_packet(uint64_t j,uint64_t *ready) { Muxer *m=ffqp_mux(j);m->sq_pkt=av_packet_alloc();*ready=!!m->sq_pkt;return true; }
bool ffqp_stream(uint64_t j,uint64_t i,uint64_t limit,uint64_t *index)
{
    MuxStream *ms=ffqp_ms(j,i);
    ms->sq_idx_mux=sq_add_stream(ffqp_mux(j)->sq_mux,(int)limit);
    *index=(int64_t)ms->sq_idx_mux;return true;
}
bool ffqp_limit(uint64_t j,uint64_t i,uint64_t maximum) { sq_limit_frames(ffqp_mux(j)->sq_mux,(int)i,maximum);return true; }
