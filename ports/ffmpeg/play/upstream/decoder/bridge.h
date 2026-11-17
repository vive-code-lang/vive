/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c, Copyright (c) 2003 Fabrice Bellard. */
#ifndef VIVE_FFPLAY_DECODER_BRIDGE_H
#define VIVE_FFPLAY_DECODER_BRIDGE_H
#include "vive_ffplay_decoder.h"
static void frame_queue_signal(FrameQueue *f);
typedef struct FFPlayDecoderThread {
    Decoder *decoder;
    int (*entry)(void *);
    const char *name;
    void *argument;
} FFPlayDecoderThread;
#define FD_D(h) ((Decoder *)(uintptr_t)(h))
#define FD_F(h) ((AVFrame *)(uintptr_t)(h))

bool ffplay_dec_blank(uint64_t h) { memset(FD_D(h),0,sizeof(Decoder)); return true; }
bool ffplay_dec_allocate_packet(uint64_t h) { FD_D(h)->pkt=av_packet_alloc(); return FD_D(h)->pkt!=NULL; }
bool ffplay_dec_bind(uint64_t h,uint64_t codec,uint64_t queue,uint64_t cond,uint64_t start,uint64_t serial) {
    Decoder *d=FD_D(h);
    d->avctx=(AVCodecContext *)(uintptr_t)codec;
    d->queue=(PacketQueue *)(uintptr_t)queue;d->empty_queue_cond=(SDL_cond *)(uintptr_t)cond;
    d->start_pts=(int64_t)start;d->pkt_serial=(int)serial;
    return true;
}
bool ffplay_dec_release_packet(uint64_t h) { av_packet_free(&FD_D(h)->pkt); return true; }
bool ffplay_dec_release_codec(uint64_t h) { avcodec_free_context(&FD_D(h)->avctx); return true; }
bool ffplay_dec_start_queue(uint64_t h) { packet_queue_start(FD_D(h)->queue); return true; }
bool ffplay_dec_abort_queue(uint64_t h) { packet_queue_abort(FD_D(h)->queue); return true; }
bool ffplay_dec_notify_frames(uint64_t h) { frame_queue_signal((FrameQueue *)(uintptr_t)h); return true; }
bool ffplay_dec_join(uint64_t h) {
    Decoder *d=FD_D(h);SDL_WaitThread(d->decoder_tid,NULL);d->decoder_tid=NULL; return true;
}
bool ffplay_dec_flush_queue(uint64_t h) { packet_queue_flush(FD_D(h)->queue); return true; }
bool ffplay_dec_launch(uint64_t h) {
    FFPlayDecoderThread *t=(FFPlayDecoderThread *)(uintptr_t)h;
    t->decoder->decoder_tid=SDL_CreateThread(t->entry,t->name,t->argument);
    return t->decoder->decoder_tid!=NULL;
}
bool ffplay_dec_launch_error(void) {
    av_log(NULL,AV_LOG_ERROR,"SDL_CreateThread(): %s\n",SDL_GetError()); return true;
}
bool ffplay_dec_serials(uint64_t h,uint64_t *queue,uint64_t *packet) {
    *queue=FD_D(h)->queue->serial;*packet=FD_D(h)->pkt_serial;return true;
}
bool ffplay_dec_aborted(uint64_t h,uint64_t *out) { *out=FD_D(h)->queue->abort_request;return true; }
bool ffplay_dec_kind(uint64_t h,uint64_t *out) { *out=FD_D(h)->avctx->codec_type;return true; }
bool ffplay_dec_receive(uint64_t h,uint64_t frame,uint64_t *out) {
    *out=(uint64_t)(int64_t)avcodec_receive_frame(FD_D(h)->avctx,FD_F(frame));return true;
}
bool ffplay_dec_video_times(uint64_t h,uint64_t *current,uint64_t *best,uint64_t *dts) {
    AVFrame *f=FD_F(h);*current=f->pts;*best=f->best_effort_timestamp;*dts=f->pkt_dts;return true;
}
bool ffplay_dec_audio_times(uint64_t h,uint64_t frame,uint64_t *current,uint64_t *rate,uint64_t *n,uint64_t *den,
                            uint64_t *predicted,uint64_t *next_n,uint64_t *next_d,uint64_t *samples) {
    Decoder *d=FD_D(h);AVFrame *f=FD_F(frame);
    *current=f->pts;*rate=f->sample_rate;*n=d->avctx->pkt_timebase.num;*den=d->avctx->pkt_timebase.den;
    *predicted=d->next_pts;*next_n=d->next_pts_tb.num;*next_d=d->next_pts_tb.den;*samples=f->nb_samples;
    return true;
}
bool ffplay_dec_set_pts(uint64_t h,uint64_t pts) { FD_F(h)->pts=(int64_t)pts;return true; }
bool ffplay_dec_set_predicted(uint64_t h,uint64_t pts,uint64_t n,uint64_t den) {
    FD_D(h)->next_pts=(int64_t)pts;FD_D(h)->next_pts_tb=(AVRational){(int)n,(int)den};return true;
}
bool ffplay_dec_set_finished(uint64_t h,uint64_t seq) { FD_D(h)->finished=(int)seq;return true; }
bool ffplay_dec_flush_codec(uint64_t h) { avcodec_flush_buffers(FD_D(h)->avctx);return true; }
bool ffplay_dec_packet_count(uint64_t h,uint64_t *out) { *out=FD_D(h)->queue->nb_packets;return true; }
bool ffplay_dec_signal_empty(uint64_t h) { SDL_CondSignal(FD_D(h)->empty_queue_cond);return true; }
bool ffplay_dec_pending(uint64_t h,uint64_t *out) { *out=FD_D(h)->packet_pending;return true; }
bool ffplay_dec_set_pending(uint64_t h,uint64_t flag) { FD_D(h)->packet_pending=(int)flag;return true; }
bool ffplay_dec_next_packet(uint64_t h,uint64_t *code) {
    Decoder *d=FD_D(h);*code=(uint64_t)(int64_t)packet_queue_get(d->queue,d->pkt,1,&d->pkt_serial);return true;
}
bool ffplay_dec_initial_clock(uint64_t h,uint64_t *pts,uint64_t *n,uint64_t *den) {
    Decoder *d=FD_D(h);*pts=d->start_pts;*n=d->start_pts_tb.num;*den=d->start_pts_tb.den;return true;
}
bool ffplay_dec_unref(uint64_t h) { av_packet_unref(FD_D(h)->pkt);return true; }
bool ffplay_dec_subtitle(uint64_t h,uint64_t target,uint64_t *code,uint64_t *received) {
    int got=0;Decoder *d=FD_D(h);
    *code=(uint64_t)(int64_t)avcodec_decode_subtitle2(d->avctx,(AVSubtitle *)(uintptr_t)target,&got,d->pkt);
    *received=got;return true;
}
bool ffplay_dec_has_data(uint64_t h,uint64_t *out) { *out=FD_D(h)->pkt->data!=NULL;return true; }
bool ffplay_dec_storage(uint64_t h,uint64_t *buffered,uint64_t *tagged) {
    *buffered=FD_D(h)->pkt->buf!=NULL;*tagged=FD_D(h)->pkt->opaque_ref!=NULL;return true;
}
bool ffplay_dec_tag_position(uint64_t h) {
    AVPacket *p=FD_D(h)->pkt;p->opaque_ref=av_buffer_allocz(sizeof(FrameData));
    if (!p->opaque_ref) return false;
    ((FrameData *)p->opaque_ref->data)->pkt_pos=p->pos;return true;
}
bool ffplay_dec_send(uint64_t h,uint64_t *code) {
    Decoder *d=FD_D(h);*code=(uint64_t)(int64_t)avcodec_send_packet(d->avctx,d->pkt);return true;
}
bool ffplay_dec_again_error(uint64_t h) {
    av_log(FD_D(h)->avctx,AV_LOG_ERROR,"Receive_frame and send_packet both returned EAGAIN, which is an API violation.\n");
    return true;
}

#undef FD_D
#undef FD_F
#endif
