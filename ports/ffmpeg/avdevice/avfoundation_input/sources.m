/* SPDX-License-Identifier: LGPL-2.1-or-later */
#import <Foundation/Foundation.h>
#import <CoreGraphics/CoreGraphics.h>
#include <objc/runtime.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavdevice/avdevice.h"
#include "libavformat/demux.h"
#include "libavutil/opt.h"

enum { FAKE_VIDEO=0, FAKE_MUXED=1, FAKE_SCREEN=2, FAKE_AUDIO=3 };
static int video_kind,video_index,audio_index,fail_audio,started,stopped,unlocked,configured;

static void require(int ok,const char *why)
{
    if (!ok) { fprintf(stderr,"synthetic AVFoundation session: %s\n",why);exit(1); }
}

@interface AVFITestDevice : NSObject {
@public int kind, index;
    NSString *label;
}
- (id)initKind:(int)type index:(int)i name:(NSString *)name;
- (NSString *)localizedName;
- (void)unlockForConfiguration;
@end
@implementation AVFITestDevice
- (id)initKind:(int)type index:(int)i name:(NSString *)name
{
    if ((self=[super init])) {kind=type;index=i;label=[name retain];}
    return self;
}
- (void)dealloc { [label release];[super dealloc]; }
- (NSString *)localizedName { return label; }
- (void)unlockForConfiguration { unlocked++; }
@end

static AVFITestDevice *fake_device(int kind,int index,NSString *name)
{
    return [[[AVFITestDevice alloc] initKind:kind index:index name:name] autorelease];
}

@interface AVFITestSession : NSObject
- (void)startRunning;
- (void)stopRunning;
@end
@implementation AVFITestSession
- (void)startRunning {started++;}
- (void)stopRunning {stopped++;}
@end

@interface AVFITestScreen : AVFITestDevice
- (id)initWithDisplayID:(CGDirectDisplayID)screen;
- (void)setMinFrameDuration:(CMTime)duration;
- (void)setCapturesCursor:(BOOL)yes;
- (void)setCapturesMouseClicks:(BOOL)yes;
@end
@implementation AVFITestScreen
- (id)initWithDisplayID:(CGDirectDisplayID)screen
{
    require(screen==52 || screen==77,"generated screen identifier");
    return [super initKind:FAKE_SCREEN index:screen==77 name:@"Synthetic display"];
}
- (void)setMinFrameDuration:(CMTime)duration {}
- (void)setCapturesCursor:(BOOL)yes {}
- (void)setCapturesMouseClicks:(BOOL)yes {}
@end

static NSArray *fake_devices(AVMediaType type)
{
    if ([type isEqualToString:AVMediaTypeVideo]) return @[fake_device(FAKE_VIDEO,0,@"Shared camera"),
                                                         fake_device(FAKE_VIDEO,1,@"Blue camera")];
    if ([type isEqualToString:AVMediaTypeMuxed]) return @[fake_device(FAKE_MUXED,0,@"Shared mux")];
    if ([type isEqualToString:AVMediaTypeAudio]) return @[fake_device(FAKE_AUDIO,0,@"Tones"),
                                                         fake_device(FAKE_AUDIO,1,@"Generated sound")];
    return @[];
}
static CGError fake_display_list(uint32_t max,CGDirectDisplayID *list,uint32_t *count)
{
    *count=2;
    if (max) { require(max>=2,"synthetic display buffer");list[0]=52;list[1]=77; }
    return kCGErrorSuccess;
}
static int fake_video(AVFormatContext *s,AVCaptureDevice *d)
{
    AVFITestDevice *device=(AVFITestDevice *)d;
    video_kind=device->kind;video_index=device->index;return 0;
}
static int fake_audio(AVFormatContext *s,AVCaptureDevice *d)
{
    audio_index=((AVFITestDevice *)d)->index;return fail_audio;
}
static int fake_config(AVFormatContext *s) { configured++;return 0; }
static id fake_default(id cls,SEL command,AVMediaType type)
{
    NSArray *devices=fake_devices(type);
    return [devices lastObject];
}

static void selection(const char *url,int vi,int ai,int vk,int vn,int an,int failed)
{
    const FFInputFormat *d=ffifmt(av_find_input_format("avfoundation"));
    require(d!=NULL,"registered input");
    AVFormatContext *s=avformat_alloc_context();s->iformat=&d->p;
    s->priv_data=av_mallocz(d->priv_data_size);*(const AVClass **)s->priv_data=d->p.priv_class;
    av_opt_set_defaults(s->priv_data);s->url=av_strdup(url);
    av_opt_set_int(s->priv_data,"video_device_index",vi,0);
    av_opt_set_int(s->priv_data,"audio_device_index",ai,0);
    video_kind=video_index=audio_index=-1;
    started=stopped=unlocked=configured=0;
    int ret=d->read_header(s);
    require(ret==(failed?AVERROR(EIO):0),"selection return code");
    if (!failed) {
        require(video_kind==vk && video_index==vn && audio_index==an,"selected device identity");
        require(started==1 && configured==(vk!=-1)+(an!=-1),"session/configuration ordering");
        require(unlocked==(vk==FAKE_VIDEO || vk==FAKE_MUXED),"video configuration unlocked once");
        d->read_close(s);
        require(stopped==1,"capture session teardown");
    }
    avformat_free_context(s);
    printf("%s %d %d -> %d %d %d status %d\n",url,vi,ai,video_kind,video_index,audio_index,ret);
}

int main(int argc,char **argv)
{
    @autoreleasepool {
        if(argc!=2)return 2;
        avdevice_register_all();
        Method m=class_getClassMethod([AVCaptureDevice class],@selector(defaultDeviceWithMediaType:));
        require(m!=NULL,"override default selection");
        method_setImplementation(m,(IMP)fake_default);
        if(!strcmp(argv[1],"paired")) {
            selection("0:1",-1,-1,FAKE_VIDEO,0,1,0);
            selection("Blue:G",-1,-1,FAKE_VIDEO,1,1,0);
            selection("Shared:none",-1,-1,FAKE_MUXED,0,-1,0);
            selection(":default",-1,-1,-1,-1,1,0);
            selection("Capture screen 1:none",-1,-1,FAKE_SCREEN,1,-1,0);
            selection("0:::)",2,0,FAKE_MUXED,0,0,0);
            selection("none:none",-1,-1,-1,-1,-1,1);
            selection("99:G",-1,-1,-1,-1,-1,1);
            selection("other:missing",-1,-1,-1,-1,-1,1);
        } else {
            selection("Capture screen -1:none",-1,-1,-1,-1,-1,1);
            fail_audio=1;
            selection("0:0",-1,-1,-1,-1,-1,1);
            require(!started,"refused audio attachment stops before running the session");
        }
    }
    return 0;
}
