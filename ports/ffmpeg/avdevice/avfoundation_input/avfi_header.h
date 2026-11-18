/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avfi.h>

typedef struct {
    AVFormatContext *ctx;
    NSArray *devices[4];
    AVCaptureDevice *video, *audio;
#if !TARGET_OS_IPHONE && __MAC_OS_X_VERSION_MIN_REQUIRED >= 1070
    CGDirectDisplayID *displays;
#endif
    uint32_t display_count;
} AVFIJob;

static AVFIJob *avfi_job(uint64_t h) { return (void *)(uintptr_t)h; }
static AVFContext *avfi_state(uint64_t h) { return avfi_job(h)->ctx->priv_data; }
static NSArray *avfi_devices(AVFIJob *j, unsigned kind)
{
    if (kind==3 && !j->devices[3]) j->devices[3]=getDevicesWithMediaType(AVMediaTypeAudio);
    return j->devices[kind];
}

bool ff_avfi_count(uint64_t h,uint64_t kind,uint64_t *n)
{
    AVFIJob *j=avfi_job(h);
    *n=kind==2 ? j->display_count : [avfi_devices(j,kind) count];
    return true;
}

bool ff_avfi_options(uint64_t h,uint64_t *list,uint64_t *video,uint64_t *audio)
{
    AVFContext *s=avfi_state(h);
    *list=s->list_devices;*video=s->video_device_index;*audio=s->audio_device_index;
    return true;
}

bool ff_avfi_matches(uint64_t h,uint64_t kind,uint64_t index,const uint8_t *input,size_t n,uint64_t *found)
{
    AVCaptureDevice *d=[avfi_devices(avfi_job(h),kind) objectAtIndex:index];
    *found=!strncmp((const char *)input,[[d localizedName] UTF8String],n);
    return true;
}

bool ff_avfi_default(uint64_t h,uint64_t audio,uint64_t *ok)
{
    AVFIJob *j=avfi_job(h);
    AVCaptureDevice *d=[AVCaptureDevice defaultDeviceWithMediaType:audio ? AVMediaTypeAudio : AVMediaTypeVideo];
    if (audio) j->audio=d; else j->video=d;
    *ok=d!=nil;
    return true;
}

bool ff_avfi_retain(uint64_t h,uint64_t kind,uint64_t index,uint64_t *ok)
{
    AVFIJob *j=avfi_job(h); AVFContext *c=j->ctx->priv_data;
    *ok=0;
    if (kind==2) {
#if !TARGET_OS_IPHONE && __MAC_OS_X_VERSION_MIN_REQUIRED >= 1070
        AVCaptureScreenInput *screen=[[[AVCaptureScreenInput alloc] initWithDisplayID:j->displays[index]] autorelease];
        if (c->framerate.num>0) [screen setMinFrameDuration:CMTimeMake(c->framerate.den,c->framerate.num)];
#if __MAC_OS_X_VERSION_MIN_REQUIRED >= 1080
        screen.capturesCursor=c->capture_cursor!=0;
#endif
        screen.capturesMouseClicks=c->capture_mouse_clicks!=0;
        c->video_is_screen=1;
        c->video_device_index=c->num_video_devices+index;
        j->video=(AVCaptureDevice *)screen;
        *ok=screen!=nil;
#endif
        return true;
    }
    AVCaptureDevice *d=[avfi_devices(j,kind) objectAtIndex:index];
    if (kind==3) {
        c->audio_device_index=index;
        j->audio=d;
    } else {
        c->video_is_muxed=kind==1;
        c->video_device_index=index+(kind==1 ? [j->devices[0] count] : 0);
        j->video=d;
    }
    *ok=d!=nil;
    return true;
}

bool ff_avfi_show(uint64_t h,uint64_t kind,uint64_t index,uint64_t visible)
{
    AVFIJob *j=avfi_job(h);
    if (kind==2)
        av_log(j->ctx,AV_LOG_INFO,"[%d] Capture screen %d\n",(int)visible,(int)index);
    else {
        AVCaptureDevice *d=[avfi_devices(j,kind) objectAtIndex:index];
        av_log(j->ctx,AV_LOG_INFO,"[%d] %s\n",(int)visible,[[d localizedName] UTF8String]);
    }
    return true;
}

bool ff_avfi_session(uint64_t h,uint64_t *ok)
{
    AVFContext *s=avfi_state(h);
    s->capture_session=[[AVCaptureSession alloc] init];
    *ok=s->capture_session!=nil;
    return true;
}
bool ff_avfi_attach(uint64_t h,uint64_t audio,uint64_t *ok)
{
    AVFIJob *j=avfi_job(h);
    *ok=audio ? add_audio_device(j->ctx,j->audio)==0 : add_video_device(j->ctx,j->video)==0;
    return true;
}
bool ff_avfi_start(uint64_t h)
{
    AVFIJob *j=avfi_job(h);AVFContext *s=j->ctx->priv_data;
    [s->capture_session startRunning];
    if (!s->video_is_screen) [j->video unlockForConfiguration];
    return true;
}
bool ff_avfi_configure(uint64_t h,uint64_t audio,uint64_t *ok)
{
    AVFIJob *j=avfi_job(h);
    *ok=audio ? get_audio_config(j->ctx)==0 : get_video_config(j->ctx)==0;
    return true;
}

static int avfi_open_capture(AVFormatContext *ctx)
{
    @autoreleasepool {
        AVFIJob job={.ctx=ctx};
        AVFContext *s=ctx->priv_data;
        int rc=pthread_mutex_init(&s->frame_lock,NULL);
        if (rc) return AVERROR(rc);
        job.devices[0]=getDevicesWithMediaType(AVMediaTypeVideo);
        job.devices[1]=getDevicesWithMediaType(AVMediaTypeMuxed);
        s->num_video_devices=[job.devices[0] count]+[job.devices[1] count];
#if !TARGET_OS_IPHONE && __MAC_OS_X_VERSION_MIN_REQUIRED >= 1070
        CGGetActiveDisplayList(0,NULL,&job.display_count);
        if (job.display_count) {
            job.displays=av_malloc_array(job.display_count,sizeof(*job.displays));
            if (!job.displays) { destroy_context(s); return AVERROR(ENOMEM); }
            if (CGGetActiveDisplayList(job.display_count,job.displays,&job.display_count)!=kCGErrorSuccess)
                job.display_count=0;
        }
#endif
        const char *url=ctx->url ? ctx->url : "";
        uint64_t code;
        rc=vive_avfi_header((uintptr_t)&job,(const uint8_t *)url,strlen(url),AVERROR(EIO),&code)
            ? (int)code : AVERROR_BUG;
#if !TARGET_OS_IPHONE && __MAC_OS_X_VERSION_MIN_REQUIRED >= 1070
        av_free(job.displays);
#endif
        if (rc<0) destroy_context(s);
        return rc;
    }
}
