/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_at_queue.h>
#include "libavcodec/codec_id.h"

typedef struct {
    AVFormatContext *ctx;
    AudioDeviceID *devices;
    UInt32 bytes;
    CFStringRef uid;
} ATOpen;

static ATOpen *at_open_job(uint64_t h) { return (void *)(uintptr_t)h; }
static ATContext *at_state(uint64_t h) { return (void *)(uintptr_t)h; }
static AudioObjectPropertyAddress at_address(AudioObjectPropertySelector selector, AudioObjectPropertyScope scope)
{
#if !TARGET_OS_IPHONE && __MAC_OS_X_VERSION_MIN_REQUIRED >= 120000
    return (AudioObjectPropertyAddress){selector,scope,kAudioObjectPropertyElementMain};
#else
    return (AudioObjectPropertyAddress){selector,scope,kAudioObjectPropertyElementMaster};
#endif
}

bool ff_at_count(uint64_t h, uint64_t *code, uint64_t *count)
{
    ATOpen *j = at_open_job(h);
    AudioObjectPropertyAddress a = at_address(kAudioHardwarePropertyDevices,kAudioObjectPropertyScopeGlobal);
    *code = AudioObjectGetPropertyDataSize(kAudioObjectSystemObject,&a,0,NULL,&j->bytes);
    *count = j->bytes / sizeof(AudioDeviceID);
    return true;
}

bool ff_at_fetch(uint64_t h, uint64_t *code, uint64_t *actual)
{
    ATOpen *j = at_open_job(h);
    AudioObjectPropertyAddress a = at_address(kAudioHardwarePropertyDevices,kAudioObjectPropertyScopeGlobal);
    *actual = 0;
    j->devices = av_malloc(j->bytes);
    if (!j->devices && j->bytes) { *code = AVERROR(ENOMEM); return true; }
    *code = AudioObjectGetPropertyData(kAudioObjectSystemObject,&a,0,NULL,&j->bytes,j->devices);
    if (*code) av_freep(&j->devices);
    else *actual = j->bytes / sizeof(*j->devices);
    return true;
}

bool ff_at_options(uint64_t h, uint64_t *list, uint64_t *index)
{
    ATContext *s = at_open_job(h)->ctx->priv_data;
    *list = s->list_devices; *index = s->audio_device_index;
    if (*list) av_log(s,AV_LOG_INFO,"CoreAudio devices:\n");
    return true;
}

static OSStatus at_device_string(AudioDeviceID device, AudioObjectPropertySelector selector,
                                 AudioObjectPropertyScope scope, CFStringRef *value)
{
    UInt32 size = sizeof(*value);
    AudioObjectPropertyAddress a = at_address(selector,scope);
    return AudioObjectGetPropertyData(device,&a,0,NULL,&size,value);
}

static void at_release_string(CFStringRef s) { if (s) CFRelease(s); }

bool ff_at_print(uint64_t h, uint64_t i)
{
    ATOpen *j = at_open_job(h);
    CFStringRef uid=NULL, name=NULL;
    if (!at_device_string(j->devices[i],kAudioDevicePropertyDeviceUID,kAudioDevicePropertyScopeInput,&uid) &&
        !at_device_string(j->devices[i],kAudioDevicePropertyDeviceNameCFString,kAudioDevicePropertyScopeInput,&name)) {
        char a[512], b[512];
        if (CFStringGetCString(name,a,sizeof(a),kCFStringEncodingUTF8) &&
            CFStringGetCString(uid,b,sizeof(b),kCFStringEncodingUTF8))
            av_log(j->ctx,AV_LOG_INFO,"[%d] %30s, %s\n",(int)i,a,b);
    }
    at_release_string(uid); at_release_string(name);
    return true;
}

bool ff_at_uid(uint64_t h, uint64_t index, uint64_t *code)
{
    ATOpen *j = at_open_job(h);
    *code = at_device_string(j->devices[index],kAudioDevicePropertyDeviceUID,kAudioObjectPropertyScopeGlobal,&j->uid);
    return true;
}

bool ff_at_streams(uint64_t h, uint64_t *count, uint64_t *audio)
{
    AVFormatContext *ctx = at_open_job(h)->ctx;
    *count = ctx->nb_streams;
    *audio = *count && ctx->streams[0]->codecpar->codec_type == AVMEDIA_TYPE_AUDIO;
    return true;
}

bool ff_at_encoding(uint64_t h,uint64_t *width,uint64_t *channels,uint64_t *floating,
                    uint64_t *signed_samples,uint64_t *big,uint64_t *planar)
{
    AVCodecParameters *p = at_open_job(h)->ctx->streams[0]->codecpar;
    enum AVSampleFormat packed = av_get_packed_sample_fmt(p->format);
    unsigned bits = av_get_bits_per_sample(p->codec_id);
    *width = bits ? bits / 8 : av_get_bytes_per_sample(p->format);
    *channels = p->ch_layout.nb_channels;
    *floating = packed == AV_SAMPLE_FMT_FLT || packed == AV_SAMPLE_FMT_DBL;
    *signed_samples = 0;
    switch (p->codec_id) {
    case AV_CODEC_ID_PCM_S8: case AV_CODEC_ID_PCM_S16LE: case AV_CODEC_ID_PCM_S16BE:
    case AV_CODEC_ID_PCM_S24LE: case AV_CODEC_ID_PCM_S24BE: case AV_CODEC_ID_PCM_S32LE:
    case AV_CODEC_ID_PCM_S32BE: case AV_CODEC_ID_PCM_S64LE: case AV_CODEC_ID_PCM_S64BE:
        *signed_samples = 1; break;
    default:
        break;
    }
    switch (p->codec_id) {
    case AV_CODEC_ID_PCM_S16BE: case AV_CODEC_ID_PCM_S24BE: case AV_CODEC_ID_PCM_S32BE:
    case AV_CODEC_ID_PCM_S64BE: case AV_CODEC_ID_PCM_F32BE: case AV_CODEC_ID_PCM_F64BE:
    case AV_CODEC_ID_PCM_U16BE: case AV_CODEC_ID_PCM_U24BE: case AV_CODEC_ID_PCM_U32BE:
        *big = 1; break;
    default:
        *big = 0;
    }
    *planar = av_sample_fmt_is_planar(p->format);
    return true;
}

static void queue_callback(void *context, AudioQueueRef queue, AudioQueueBufferRef buffer)
{
    vive_at_consumed((uintptr_t)context,(uintptr_t)buffer);
}

bool ff_at_create(uint64_t h, uint64_t bits, uint64_t frame, uint64_t flags, uint64_t *code)
{
    ATOpen *j = at_open_job(h);
    ATContext *s = j->ctx->priv_data;
    AVCodecParameters *p = j->ctx->streams[0]->codecpar;
    AudioStreamBasicDescription fmt = {.mSampleRate=p->sample_rate, .mFormatID=kAudioFormatLinearPCM,
        .mBytesPerPacket=frame, .mFramesPerPacket=1, .mBytesPerFrame=frame,
        .mChannelsPerFrame=p->ch_layout.nb_channels, .mBitsPerChannel=bits};
    if (flags & 1) fmt.mFormatFlags |= kLinearPCMFormatFlagIsFloat;
    if (flags & 2) fmt.mFormatFlags |= kLinearPCMFormatFlagIsSignedInteger;
    if (flags & 4) fmt.mFormatFlags |= kLinearPCMFormatFlagIsBigEndian;
    if (flags & 8) fmt.mFormatFlags |= kAudioFormatFlagIsNonInterleaved;
    *code = AudioQueueNewOutput(&fmt,queue_callback,s,NULL,kCFRunLoopCommonModes,0,&s->queue);
    return true;
}

bool ff_at_bind(uint64_t h, uint64_t *code)
{
    ATOpen *j = at_open_job(h); ATContext *s = j->ctx->priv_data;
    *code = AudioQueueSetProperty(s->queue,kAudioQueueProperty_CurrentDevice,&j->uid,sizeof(j->uid));
    return true;
}
bool ff_at_start(uint64_t h, uint64_t *code)
{
    ATOpen *j = at_open_job(h); ATContext *s = j->ctx->priv_data;
    *code = AudioQueueStart(s->queue,NULL);
    return true;
}
bool ff_at_clean(uint64_t h)
{
    ATOpen *j = at_open_job(h);
    av_freep(&j->devices);
    at_release_string(j->uid);
    return true;
}
bool ff_at_dispose_failed(uint64_t h)
{
    ATOpen *j = at_open_job(h); ATContext *s = j->ctx->priv_data;
    AudioQueueDispose(s->queue,true); s->queue = NULL;
    return true;
}
bool ff_at_current(uint64_t h,uint64_t *i) { *i = at_state(h)->cur_buf; return true; }
bool ff_at_acquire(uint64_t h,uint64_t i,uint64_t *capacity)
{
    ATContext *s = at_state(h);
    pthread_mutex_lock(&s->mutex);
    while (s->in_use[i]) pthread_cond_wait(&s->available,&s->mutex);
    s->in_use[i] = true;
    s->cur_buf = i;
    *capacity = s->buffer[i] ? s->buffer[i]->mAudioDataBytesCapacity : UINT64_MAX;
    pthread_mutex_unlock(&s->mutex);
    return true;
}

bool ff_at_buffer(uint64_t h,uint64_t i,uint64_t bytes,uint64_t *code)
{
    ATContext *s = at_state(h);
    AudioQueueBufferRef fresh = NULL;
    *code = AudioQueueAllocateBuffer(s->queue,bytes,&fresh);
    if (*code) return true;
    pthread_mutex_lock(&s->mutex);
    AudioQueueBufferRef old = s->buffer[i];
    s->buffer[i] = fresh;
    pthread_mutex_unlock(&s->mutex);
    if (old) {
        *code = AudioQueueFreeBuffer(s->queue,old);
        if (*code) {
            pthread_mutex_lock(&s->mutex);
            s->buffer[i] = old;
            pthread_mutex_unlock(&s->mutex);
            AudioQueueFreeBuffer(s->queue,fresh);
        }
    }
    return true;
}

bool ff_at_submit(uint64_t h,uint64_t pkt,uint64_t i,uint64_t *code)
{
    ATContext *s = at_state(h); AVPacket *p = (void *)(uintptr_t)pkt;
    AudioQueueBufferRef buffer = s->buffer[i];
    memcpy(buffer->mAudioData,p->data,p->size);
    buffer->mAudioDataByteSize = p->size;
    *code = AudioQueueEnqueueBuffer(s->queue,buffer,0,NULL);
    return true;
}

bool ff_at_release_slot(uint64_t h,uint64_t i)
{
    ATContext *s = at_state(h);
    pthread_mutex_lock(&s->mutex);
    s->in_use[i] = false;
    pthread_cond_broadcast(&s->available);
    pthread_mutex_unlock(&s->mutex);
    return true;
}

bool ff_at_slot(uint64_t h,uint64_t buffer,uint64_t *i)
{
    ATContext *s = at_state(h);
    AudioQueueBufferRef b = (void *)(uintptr_t)buffer;
    pthread_mutex_lock(&s->mutex);
    *i = b == s->buffer[0] ? 0 : b == s->buffer[1] ? 1 : 2;
    pthread_mutex_unlock(&s->mutex);
    return true;
}
bool ff_at_flush(uint64_t h) { AudioQueueFlush(at_state(h)->queue); return true; }
bool ff_at_close(uint64_t h) { AudioQueueDispose(at_state(h)->queue,true); return true; }

static av_cold int at_write_header(AVFormatContext *ctx)
{
    ATContext *s = ctx->priv_data;
    ATOpen job = {.ctx=ctx};
    const char *name = ctx->url ? ctx->url : "";
    uint64_t code;
    int ret = pthread_mutex_init(&s->mutex,NULL);
    if (ret) return AVERROR(ret);
    ret = pthread_cond_init(&s->available,NULL);
    if (ret) { pthread_mutex_destroy(&s->mutex); return AVERROR(ret); }
    ret = vive_at_open((uintptr_t)&job,(const uint8_t *)name,strlen(name),AVERROR(EINVAL),AVERROR(ENOMEM),&code)
        ? (int)code : AVERROR_BUG;
    if (ret<0) { pthread_cond_destroy(&s->available); pthread_mutex_destroy(&s->mutex); }
    return ret;
}
static int at_write_packet(AVFormatContext *ctx,AVPacket *p)
{
    uint64_t code;
    return vive_at_packet((uintptr_t)ctx->priv_data,(uintptr_t)p,p->size,AVERROR(ENOMEM),AVERROR(EINVAL),&code)
        ? (int)code : AVERROR_BUG;
}
static av_cold int at_write_trailer(AVFormatContext *ctx)
{
    ATContext *s = ctx->priv_data;
    uint64_t code;
    bool ok = vive_at_close((uintptr_t)s,&code);
    pthread_cond_destroy(&s->available); pthread_mutex_destroy(&s->mutex);
    return ok ? (int)code : AVERROR_BUG;
}
