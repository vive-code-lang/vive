/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avf_packet.h>

typedef struct { AVFormatContext *format; AVFContext *state; AVPacket *packet; } AVFPacket;
static AVFPacket *avf_item(uint64_t h) { return (void *)(uintptr_t)h; }

bool ff_avf_acquire(uint64_t h,uint64_t *video,uint64_t *audio,uint64_t *quit)
{
    AVFContext *s = avf_item(h)->state;
    lock_frames(s);
    *video = (uintptr_t)s->current_frame;
    *audio = (uintptr_t)s->current_audio_frame;
    *quit = s->observed_quit;
    return true;
}
bool ff_avf_release(uint64_t h) { unlock_frames(avf_item(h)->state); return true; }

bool ff_avf_payload(uint64_t h,uint64_t sample,uint64_t *image,uint64_t *block,uint64_t *size)
{
    CMSampleBufferRef s = (void *)(uintptr_t)sample;
    CVImageBufferRef img = CMSampleBufferGetImageBuffer(s);
    CMBlockBufferRef b = CMSampleBufferGetDataBuffer(s);
    *image = (uintptr_t)img;
    *block = (uintptr_t)b;
    *size = img ? CVPixelBufferGetDataSize(img) : b ? CMBlockBufferGetDataLength(b) : 0;
    return true;
}
bool ff_avf_layout(uint64_t h,uint64_t *planar,uint64_t *channels,uint64_t *width,uint64_t *capacity)
{
    AVFContext *c = avf_item(h)->state;
    *planar = c->audio_non_interleaved; *channels = c->audio_channels;
    *width = c->audio_bits_per_sample / 8; *capacity = c->audio_buffer_size;
    return true;
}
bool ff_avf_allocate(uint64_t h,uint64_t bytes,uint64_t *ok)
{
    *ok = av_new_packet(avf_item(h)->packet,bytes) >= 0;
    return true;
}
bool ff_avf_scratch(uint64_t h,uint64_t bytes,uint64_t *ok)
{
    AVFContext *c = avf_item(h)->state;
    void *p = av_realloc(c->audio_buffer,bytes);
    *ok = p != NULL;
    if (p) { c->audio_buffer = p; c->audio_buffer_size = bytes; }
    return true;
}
bool ff_avf_copy_audio(uint64_t h,uint64_t block,uint64_t temporary,uint64_t *ok)
{
    AVFPacket *item = avf_item(h);
    void *dest = temporary ? (void *)item->state->audio_buffer : item->packet->data;
    *ok = CMBlockBufferCopyDataBytes((void *)(uintptr_t)block,0,item->packet->size,dest) == kCMBlockBufferNoErr;
    return true;
}
bool ff_avf_planes(uint64_t h,uint64_t channels,uint64_t width,uint64_t *ok)
{
    AVFPacket *item = avf_item(h);
    return vive_avf_interleave((uint8_t *)item->state->audio_buffer,item->packet->size,
                               item->packet->data,item->packet->size,channels,width,ok);
}
bool ff_avf_video_copy(uint64_t h,uint64_t image,uint64_t *code)
{
    AVFPacket *j = avf_item(h);
    CVPixelBufferRef pixel = (void *)(uintptr_t)image;
    CVReturn lock = CVPixelBufferLockBaseAddress(pixel,kCVPixelBufferLock_ReadOnly);
    if (lock != kCVReturnSuccess) { *code = AVERROR_EXTERNAL; return true; }
    int strides[4] = {0};
    const uint8_t *planes[4] = {0};
    size_t count = CVPixelBufferIsPlanar(pixel) ? CVPixelBufferGetPlaneCount(pixel) : 1;
    int ret = AVERROR(EINVAL);
    if (count <= FF_ARRAY_ELEMS(planes)) {
        for (size_t i = 0; i < count; i++) {
            if (CVPixelBufferIsPlanar(pixel)) {
                strides[i] = CVPixelBufferGetBytesPerRowOfPlane(pixel,i);
                planes[i] = CVPixelBufferGetBaseAddressOfPlane(pixel,i);
            } else {
                strides[i] = CVPixelBufferGetBytesPerRow(pixel);
                planes[i] = CVPixelBufferGetBaseAddress(pixel);
            }
        }
        ret = av_image_copy_to_buffer(j->packet->data,j->packet->size,planes,strides,j->state->pixel_format,
                                      CVPixelBufferGetWidth(pixel),CVPixelBufferGetHeight(pixel),1);
        if (ret >= 0) av_shrink_packet(j->packet,ret);
    }
    CVPixelBufferUnlockBaseAddress(pixel,kCVPixelBufferLock_ReadOnly);
    *code = ret;
    return true;
}
bool ff_avf_timing(uint64_t h,uint64_t sample,uint64_t audio)
{
    AVFPacket *j = avf_item(h);
    CMSampleTimingInfo timing;
    CMItemCount count;
    if (CMSampleBufferGetOutputSampleTimingInfoArray((void *)(uintptr_t)sample,1,&timing,&count) == noErr &&
        CMTIME_IS_NUMERIC(timing.presentationTimeStamp) && timing.presentationTimeStamp.timescale > 0)
        j->packet->pts = j->packet->dts = av_rescale_q(timing.presentationTimeStamp.value,
            av_make_q(1,timing.presentationTimeStamp.timescale),avf_time_base_q);
    j->packet->stream_index = audio ? j->state->audio_stream_index : j->state->video_stream_index;
    j->packet->flags |= AV_PKT_FLAG_KEY;
    return true;
}
bool ff_avf_pop(uint64_t h,uint64_t audio)
{
    AVFContext *s = avf_item(h)->state;
    CMSampleBufferRef *slot = audio ? &s->current_audio_frame : &s->current_frame;
    CFRelease(*slot); *slot = NULL;
    return true;
}
bool ff_avf_discard(uint64_t h) { av_packet_unref(avf_item(h)->packet); return true; }

static int avf_read_packet(AVFormatContext *s,AVPacket *pkt)
{
    AVFPacket item = {s,s->priv_data,pkt};
    uint64_t ret;
    return vive_avf_packet((uintptr_t)&item,AVERROR(EAGAIN),AVERROR_EOF,AVERROR(EINVAL),AVERROR(EIO),AVERROR(ENOMEM),&ret)
        ? (int)ret : AVERROR_BUG;
}
