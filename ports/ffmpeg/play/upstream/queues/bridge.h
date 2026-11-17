/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c, Copyright (c) 2003 Fabrice Bellard. */
#ifndef VIVE_FFPLAY_QUEUE_BRIDGE_H
#define VIVE_FFPLAY_QUEUE_BRIDGE_H
#include "vive_ffplay_queues.h"

#define VQ_AT(type, handle) ((type *)(uintptr_t)(handle))
#define VQ_PACKET(handle) VQ_AT(PacketQueue,handle)
#define VQ_FRAME(handle) VQ_AT(FrameQueue,handle)

bool ffplay_q_lock(uint64_t h) { SDL_LockMutex(VQ_AT(SDL_mutex,h)); return true; }
bool ffplay_q_unlock(uint64_t h) { SDL_UnlockMutex(VQ_AT(SDL_mutex,h)); return true; }
bool ffplay_q_signal(uint64_t h) { SDL_CondSignal(VQ_AT(SDL_cond,h)); return true; }
bool ffplay_q_wait(uint64_t cond,uint64_t mutex) {
    SDL_CondWait(VQ_AT(SDL_cond,cond),VQ_AT(SDL_mutex,mutex)); return true;
}
bool ffplay_q_destroy_mutex(uint64_t h) { SDL_DestroyMutex(VQ_AT(SDL_mutex,h)); return true; }
bool ffplay_q_destroy_cond(uint64_t h) { SDL_DestroyCond(VQ_AT(SDL_cond,h)); return true; }

static bool ffplay_q_create_mutex(SDL_mutex **out) {
    *out=SDL_CreateMutex();
    if (!*out) av_log(NULL,AV_LOG_FATAL,"SDL_CreateMutex(): %s\n",SDL_GetError());
    return *out!=NULL;
}
static bool ffplay_q_create_cond(SDL_cond **out) {
    *out=SDL_CreateCond();
    if (!*out) av_log(NULL,AV_LOG_FATAL,"SDL_CreateCond(): %s\n",SDL_GetError());
    return *out!=NULL;
}
#define VQ_SYNC(prefix, type) \
bool prefix##_blank(uint64_t q) { memset(VQ_AT(type,q),0,sizeof(type)); return true; } \
bool prefix##_new_mutex(uint64_t q) { return ffplay_q_create_mutex(&VQ_AT(type,q)->mutex); } \
bool prefix##_new_cond(uint64_t q) { return ffplay_q_create_cond(&VQ_AT(type,q)->cond); } \
bool prefix##_sync(uint64_t q,uint64_t *m,uint64_t *c) { \
    *m=(uintptr_t)VQ_AT(type,q)->mutex; *c=(uintptr_t)VQ_AT(type,q)->cond; return true; \
}
VQ_SYNC(ffplay_pq, PacketQueue)
VQ_SYNC(ffplay_fq, FrameQueue)
#undef VQ_SYNC

bool ffplay_pq_allocate_fifo(uint64_t h) {
    PacketQueue *q=VQ_PACKET(h);
    q->pkt_list=av_fifo_alloc2(1,sizeof(MyAVPacketList),AV_FIFO_FLAG_AUTO_GROW);
    return q->pkt_list!=NULL;
}
bool ffplay_pq_fifo_present(uint64_t h,uint64_t *yes) { *yes=VQ_PACKET(h)->pkt_list!=NULL;return true; }
bool ffplay_pq_free_fifo(uint64_t h) { av_fifo_freep2(&VQ_PACKET(h)->pkt_list); return true; }

#define VQ_READ(name, type, field) \
bool name(uint64_t h,uint64_t *out) { *out=VQ_AT(type,h)->field; return true; }
#define VQ_WRITE(name, type, field) \
bool name(uint64_t h,uint64_t value) { VQ_AT(type,h)->field=(int)value; return true; }
VQ_READ(ffplay_pq_aborted, PacketQueue, abort_request)
VQ_WRITE(ffplay_pq_abort_flag, PacketQueue, abort_request)
VQ_READ(ffplay_pq_serial, PacketQueue, serial)
VQ_WRITE(ffplay_pq_set_serial, PacketQueue, serial)
VQ_READ(ffplay_fq_max, FrameQueue, max_size)
VQ_READ(ffplay_fq_count, FrameQueue, size)
VQ_WRITE(ffplay_fq_set_count, FrameQueue, size)
VQ_READ(ffplay_fq_read, FrameQueue, rindex)
VQ_WRITE(ffplay_fq_set_read, FrameQueue, rindex)
VQ_READ(ffplay_fq_write, FrameQueue, windex)
VQ_WRITE(ffplay_fq_set_write, FrameQueue, windex)
VQ_READ(ffplay_fq_shown, FrameQueue, rindex_shown)
VQ_READ(ffplay_fq_keep_last, FrameQueue, keep_last)
VQ_READ(ffplay_fq_serial, Frame, serial)
VQ_READ(ffplay_fq_pos, Frame, pos)
#undef VQ_READ
#undef VQ_WRITE

bool ffplay_pq_counts(uint64_t h,uint64_t *count,uint64_t *bytes,uint64_t *duration) {
    PacketQueue *q=VQ_PACKET(h);
    *count=q->nb_packets; *bytes=q->size; *duration=q->duration;
    return true;
}
bool ffplay_pq_set_counts(uint64_t h,uint64_t count,uint64_t bytes,uint64_t duration) {
    PacketQueue *q=VQ_PACKET(h);
    q->nb_packets=(int)count; q->size=(int)bytes; q->duration=(int64_t)duration;
    return true;
}
bool ffplay_pq_push(uint64_t h,uint64_t pkt,uint64_t sequence,uint64_t *status) {
    MyAVPacketList item={.pkt=VQ_AT(AVPacket,pkt),.serial=(int)sequence};
    *status=(uint64_t)(int64_t)av_fifo_write(VQ_PACKET(h)->pkt_list,&item,1);
    return true;
}
bool ffplay_pq_pop(uint64_t h,uint64_t *pkt,uint64_t *sequence) {
    MyAVPacketList item;
    if (av_fifo_read(VQ_PACKET(h)->pkt_list,&item,1)<0) return false;
    *pkt=(uintptr_t)item.pkt; *sequence=(uint64_t)(int64_t)item.serial;
    return true;
}
bool ffplay_q_packet_new(uint64_t *pkt) { *pkt=(uintptr_t)av_packet_alloc(); return true; }
bool ffplay_q_packet_unref(uint64_t pkt) { av_packet_unref(VQ_AT(AVPacket,pkt)); return true; }
bool ffplay_q_packet_move(uint64_t dst,uint64_t src) {
    av_packet_move_ref(VQ_AT(AVPacket,dst),VQ_AT(AVPacket,src)); return true;
}
bool ffplay_q_packet_free(uint64_t pkt) {
    AVPacket *p=VQ_AT(AVPacket,pkt); av_packet_free(&p); return true;
}
bool ffplay_q_packet_stream(uint64_t pkt,uint64_t stream) {
    VQ_AT(AVPacket,pkt)->stream_index=(int)stream; return true;
}
bool ffplay_q_publish_serial(uint64_t address,uint64_t serial) {
    *VQ_AT(int,address)=(int)serial; return true;
}
bool ffplay_q_packet_extent(uint64_t pkt,uint64_t *payload,uint64_t *node,uint64_t *duration) {
    AVPacket *p=VQ_AT(AVPacket,pkt);
    *payload=p->size; *node=sizeof(MyAVPacketList); *duration=p->duration;
    return true;
}
bool ffplay_fq_config(uint64_t h,uint64_t packets,uint64_t maximum,uint64_t keep) {
    FrameQueue *q=VQ_FRAME(h);
    q->pktq=VQ_PACKET(packets); q->max_size=(int)maximum; q->keep_last=(int)keep;
    return true;
}
bool ffplay_fq_new_frame(uint64_t h,uint64_t i) {
    Frame *f=&VQ_FRAME(h)->queue[i]; f->frame=av_frame_alloc(); return f->frame!=NULL;
}
bool ffplay_fq_free_frame(uint64_t h,uint64_t i) {
    av_frame_free(&VQ_FRAME(h)->queue[i].frame); return true;
}
bool ffplay_fq_frame(uint64_t h,uint64_t i,uint64_t *frame) {
    *frame=(uintptr_t)&VQ_FRAME(h)->queue[i]; return true;
}
bool ffplay_fq_unref_pixels(uint64_t frame) { av_frame_unref(VQ_AT(Frame,frame)->frame); return true; }
bool ffplay_fq_unref_subtitle(uint64_t frame) { avsubtitle_free(&VQ_AT(Frame,frame)->sub); return true; }
bool ffplay_fq_mark_shown(uint64_t h) { VQ_FRAME(h)->rindex_shown=1; return true; }
bool ffplay_fq_packets(uint64_t h,uint64_t *p) { *p=(uintptr_t)VQ_FRAME(h)->pktq; return true; }

#undef VQ_AT
#undef VQ_PACKET
#undef VQ_FRAME
#endif
