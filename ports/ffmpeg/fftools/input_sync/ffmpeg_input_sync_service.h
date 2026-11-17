/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_input_sync.h"
bool ffis_count(uint64_t *count) { *count=nb_input_files; return true; }
bool ffis_timing(uint64_t i, uint64_t *start, uint64_t *effective, uint64_t *realtime,
                 uint64_t *seek, uint64_t *reference, uint64_t *offset)
{
    const InputFile *f=input_files[i];
    *start=f->ctx->start_time; *effective=f->start_time_effective; *realtime=f->ctx->start_time_realtime;
    *seek=f->start_time; *reference=(int64_t)f->input_sync_ref; *offset=f->input_ts_offset;
    return true;
}
bool ffis_format(uint64_t i, uint64_t *discontinuous, uint64_t *streams)
{
    const AVFormatContext *f=input_files[i]->ctx;
    *discontinuous=!!(f->iformat->flags&AVFMT_TS_DISCONT); *streams=f->nb_streams; return true;
}
bool ffis_stream(uint64_t i,uint64_t j,uint64_t *discarded,uint64_t *known,uint64_t *ts)
{
    const AVStream *s=input_files[i]->ctx->streams[j];
    *discarded=s->discard==AVDISCARD_ALL; *known=s->start_time!=AV_NOPTS_VALUE;
    *ts=*known && !*discarded ? av_rescale_q(s->start_time,s->time_base,AV_TIME_BASE_Q) : 0;
    return true;
}
bool ffis_effective(uint64_t i,uint64_t v) { input_files[i]->start_time_effective=(int64_t)v; return true; }
bool ffis_offset(uint64_t i,uint64_t v) { input_files[i]->ts_offset=(int64_t)v; return true; }
bool ffis_add_offset(uint64_t i,uint64_t v) { input_files[i]->ts_offset+=(int64_t)v; return true; }
bool ffis_message(uint64_t event,uint64_t self,uint64_t ref,uint64_t value)
{
    switch(event) {
    case 0: av_log(NULL,AV_LOG_VERBOSE,"Correcting start time of Input #%d by %"PRId64" us.\n",(int)self,(int64_t)value); break;
    case 1: av_log(NULL,AV_LOG_FATAL,"-isync for input %d references non-existent input %d.\n",(int)self,(int)ref); break;
    case 2: av_log(NULL,AV_LOG_FATAL,"Use of -isync requires that start_at_zero be set if copyts is set.\n"); break;
    case 3: av_log(NULL,AV_LOG_ERROR,"-isync for input %d references a resynced input %d. Sync not set.\n",(int)self,(int)ref); break;
    case 4: av_log(NULL,AV_LOG_INFO,"Unable to identify start times for Inputs #%d and %d both. No sync adjustment made.\n",(int)self,(int)ref); break;
    case 5: av_log(NULL,AV_LOG_INFO,"Adjusted ts offset for Input #%d by %"PRId64" us to sync with Input #%d.\n",(int)self,(int64_t)value,(int)ref); break;
    }
    return true;
}
