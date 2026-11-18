/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The executable supplies all HAL and AudioQueue symbols used by the
 * registered output device. No audio hardware or system device list is used. */
#import <AudioToolbox/AudioToolbox.h>
#include "libavdevice/avdevice.h"
#include "libavformat/mux.h"
#include "libavutil/opt.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_BUFFERS = 16 };
enum Failure { OK, DEVICE_SIZE, DEVICE_LIST, DEVICE_UID, CREATE, BIND, START, ALLOCATE, ENQUEUE };
static enum Failure failure;
static int marker, live, created, disposed, frees, selected, lists, calls, async_callbacks;
static const AudioQueueRef fake_queue = (void *)&marker;
static AudioQueueOutputCallback consumed;
static void *owner;
static AudioStreamBasicDescription format;
static AudioQueueBufferRef allocations[MAX_BUFFERS];
static const uint8_t *expected_bytes;
static unsigned expected_size;

static void require(int b,const char *s) { if (!b) { fprintf(stderr,"fake AudioQueue: %s\n",s); exit(1); } }

OSStatus AudioObjectGetPropertyDataSize(AudioObjectID id,const AudioObjectPropertyAddress *p,UInt32 q,
                                      const void *v,UInt32 *size)
{
    require(id==kAudioObjectSystemObject && p->mSelector==kAudioHardwarePropertyDevices,"fake device inventory");
    *size=2*sizeof(AudioDeviceID);
    return failure==DEVICE_SIZE ? -1 : noErr;
}
OSStatus AudioObjectGetPropertyData(AudioObjectID id,const AudioObjectPropertyAddress *p,UInt32 q,
                                  const void *v,UInt32 *size,void *data)
{
    if (id==kAudioObjectSystemObject) {
        require(p->mSelector==kAudioHardwarePropertyDevices && *size==sizeof(AudioDeviceID)*2,"fake devices");
        AudioDeviceID nodes[]={11,49};
        memcpy(data,nodes,sizeof(nodes));
        return failure==DEVICE_LIST ? -1 : noErr;
    }
    require(id==11 || id==49,"selected device exists");
    if (p->mSelector==kAudioDevicePropertyDeviceUID) {
        if (failure==DEVICE_UID) return -1;
        CFStringRef s=id==11 ? CFSTR("virtual-A") : CFSTR("virtual-B");
        *(CFStringRef *)data=CFRetain(s);
    } else {
        require(p->mSelector==kAudioDevicePropertyDeviceNameCFString,"fake device label");
        *(CFStringRef*)data=CFRetain(CFSTR("Generated audio"));
        lists++;
    }
    return noErr;
}
OSStatus AudioQueueNewOutput(const AudioStreamBasicDescription *f,AudioQueueOutputCallback callback,void *user,
                            CFRunLoopRef loop,CFStringRef mode,UInt32 flags,AudioQueueRef *queue)
{
    if (failure==CREATE) return kAudioFormatUnsupportedDataFormatError;
    require(!live,"one live fake queue");
    *queue=fake_queue;format=*f;owner=user;consumed=callback;live=1;created++;
    return noErr;
}
OSStatus AudioQueueSetProperty(AudioQueueRef queue,AudioQueuePropertyID key,const void *data,UInt32 size)
{
    require(queue==fake_queue && live && key==kAudioQueueProperty_CurrentDevice,"device selection");
    if (failure==BIND) return -1;
    CFStringRef uid=*(CFStringRef*)data;
    selected=CFEqual(uid,CFSTR("virtual-B")) ? 1 : 0;
    return noErr;
}
OSStatus AudioQueueStart(AudioQueueRef queue,const AudioTimeStamp *at)
{
    require(queue==fake_queue && live,"fake queue start");
    return failure==START ? -1 : noErr;
}
OSStatus AudioQueueAllocateBuffer(AudioQueueRef queue,UInt32 size,AudioQueueBufferRef *result)
{
    require(queue==fake_queue && live,"fake queue allocator");
    if (failure==ALLOCATE) return -1;
    for (int i=0;i<MAX_BUFFERS;i++) if (!allocations[i]) {
        AudioQueueBuffer initial={.mAudioDataBytesCapacity=size,.mAudioData=calloc(size+1,1)};
        void *mem=malloc(sizeof(initial));
        memcpy(mem,&initial,sizeof(initial));
        allocations[i]=mem;*result=mem;
        return noErr;
    }
    return -1;
}
OSStatus AudioQueueFreeBuffer(AudioQueueRef queue,AudioQueueBufferRef buffer)
{
    require(queue==fake_queue && live,"free on live queue");
    for (int i=0;i<MAX_BUFFERS;i++) if (allocations[i]==buffer) {
        free(buffer->mAudioData);free(buffer);allocations[i]=NULL;frees++;
        return noErr;
    }
    return -1;
}
static void *release(void *buffer) { consumed(owner,fake_queue,buffer); return NULL; }
OSStatus AudioQueueEnqueueBuffer(AudioQueueRef queue,AudioQueueBufferRef b,UInt32 n,const AudioStreamPacketDescription *desc)
{
    require(queue==fake_queue && live && b->mAudioDataByteSize==expected_size &&
            !memcmp(b->mAudioData,expected_bytes,expected_size),"enqueued complete packet");
    if (failure==ENQUEUE) return -1;
    calls++;
    if (async_callbacks) {
        pthread_t t;
        require(!pthread_create(&t,NULL,release,b),"spawn completion callback");
        pthread_join(t,NULL);
    } else release(b);
    return noErr;
}
OSStatus AudioQueueFlush(AudioQueueRef queue)
{
    require(queue==fake_queue && live,"queue flush");
    return noErr;
}
OSStatus AudioQueueDispose(AudioQueueRef queue,Boolean immediate)
{
    require(queue==fake_queue && live && immediate,"queue disposal");
    for (int i=0;i<MAX_BUFFERS;i++) if (allocations[i]) AudioQueueFreeBuffer(queue,allocations[i]);
    live=0;disposed++;
    return noErr;
}

static AVFormatContext *device(const char *name,enum AVCodecID codec,enum AVSampleFormat sample)
{
    AVFormatContext *s=NULL;
    require(avformat_alloc_output_context2(&s,NULL,"audiotoolbox",name)==0,"registered output device");
    AVCodecParameters *p=avformat_new_stream(s,NULL)->codecpar;
    p->codec_type=AVMEDIA_TYPE_AUDIO;p->codec_id=codec;p->format=sample;
    p->ch_layout.nb_channels=2;p->sample_rate=48000;
    selected=-1;
    return s;
}

static void playback(const char *name,int option,int list,enum AVCodecID codec,enum AVSampleFormat sample,
                     int width,unsigned flags,int expected_device,int extended)
{
    AVFormatContext *s=device(name,codec,sample);
    const FFOutputFormat *d=ffofmt(s->oformat);
    av_opt_set_int(s->priv_data,"audio_device_index",option,0);
    av_opt_set_int(s->priv_data,"list_devices",list,0);
    lists=calls=frees=0;
    require(d->write_header(s)==0,"open");
    require(selected==expected_device && lists==(list ? 2 : 0),"selected UID and displayed devices");
    require(format.mFormatID==kAudioFormatLinearPCM && format.mBitsPerChannel==width*8 &&
            format.mFormatFlags==flags && format.mBytesPerFrame==width*(av_sample_fmt_is_planar(sample)?1:2) &&
            format.mChannelsPerFrame==2 && format.mSampleRate==48000,"negotiated PCM format");
    uint8_t wire[23];
    for (unsigned i=0;i<sizeof(wire);i++) wire[i]=i*7+9;
    for (unsigned i=0;i<4;i++) {
        unsigned n= i==2 ? 17:11;
        AVPacket p={.data=wire+i,.size=n};
        expected_bytes=p.data;expected_size=n;
        require(d->write_packet(s,&p)==0,"registered write");
    }
    if (extended) require(frees==1,"replaced differently sized buffer released");
    require(d->write_trailer(s)==0 && calls==4 && !live,"complete playback");
    printf("device %d lists %d pcm %u %u %u packets %d\n",selected,lists,
           (unsigned)format.mBitsPerChannel,(unsigned)format.mBytesPerFrame,(unsigned)format.mFormatFlags,calls);
    avformat_free_context(s);
}
static void failed_open(const char *url,enum Failure f)
{
    failure=f;
    AVFormatContext *s=device(url,AV_CODEC_ID_PCM_S16LE,AV_SAMPLE_FMT_S16);
    require(ffofmt(s->oformat)->write_header(s)==AVERROR(EINVAL) && !live && created==disposed,
            "failed header releases queue");
    avformat_free_context(s);
    failure=OK;
}
static void failed_write(void)
{
    AVFormatContext *s=device("1",AV_CODEC_ID_PCM_S16LE,AV_SAMPLE_FMT_S16);
    const FFOutputFormat *d=ffofmt(s->oformat);
    require(d->write_header(s)==0,"recovery queue");
    uint8_t bytes[]={7,11,13};
    AVPacket p={.data=bytes,.size=3};
    expected_bytes=bytes;expected_size=3;
    failure=ALLOCATE;require(d->write_packet(s,&p)==AVERROR(ENOMEM),"allocation refused");
    failure=ENQUEUE;require(d->write_packet(s,&p)==AVERROR(EINVAL),"enqueue refused");
    failure=OK;require(d->write_packet(s,&p)==0,"released slot can be reused");
    d->write_trailer(s);
    avformat_free_context(s);
}

int main(int argc,char **argv)
{
    if (argc!=2) return 2;
    avdevice_register_all();
    if (!strcmp(argv[1],"paired")) {
        playback("0",1,0,AV_CODEC_ID_PCM_S16LE,AV_SAMPLE_FMT_S16,2,kLinearPCMFormatFlagIsSignedInteger,1,0);
        playback("1suffix",-1,1,AV_CODEC_ID_PCM_F32LE,AV_SAMPLE_FMT_FLT,4,kLinearPCMFormatFlagIsFloat,1,0);
    } else {
        async_callbacks=1;
        playback("default",-1,0,AV_CODEC_ID_PCM_S24BE,AV_SAMPLE_FMT_S32,3,
                 kLinearPCMFormatFlagIsSignedInteger|kLinearPCMFormatFlagIsBigEndian,-1,1);
        playback("0",-1,0,AV_CODEC_ID_PCM_F64BE,AV_SAMPLE_FMT_DBLP,8,
                 kLinearPCMFormatFlagIsFloat|kLinearPCMFormatFlagIsBigEndian|kAudioFormatFlagIsNonInterleaved,0,1);
        playback("1",-1,0,AV_CODEC_ID_PCM_U16BE,AV_SAMPLE_FMT_S16,2,kLinearPCMFormatFlagIsBigEndian,1,1);
        failed_open("2",OK); failed_open("1",DEVICE_SIZE); failed_open("1",DEVICE_LIST);
        failed_open("1",DEVICE_UID); failed_open("1",CREATE); failed_open("1",BIND); failed_open("1",START);
        failed_write();
        require(created==disposed && !live,"all queues released");
        puts("header and write failures release all fake queue resources");
    }
    return 0;
}
