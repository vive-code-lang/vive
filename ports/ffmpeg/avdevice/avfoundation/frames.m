/* SPDX-License-Identifier: LGPL-2.1-or-later */
#import <Foundation/Foundation.h>
#import <CoreMedia/CoreMedia.h>
#import <CoreVideo/CoreVideo.h>
#include "libavdevice/avdevice.h"
#include "libavformat/demux.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void avf_test_open(AVFormatContext *);
void avf_test_frame(AVFormatContext *,CMSampleBufferRef,int);
void avf_test_audio(AVFormatContext *,int,int,int,int);
void avf_test_quit(AVFormatContext *);
static void require(int b,const char *msg) { if (!b) { fprintf(stderr,"AVFoundation fixture: %s\n",msg);exit(1); } }
static AVFormatContext *context(void)
{
    const FFInputFormat *d=ffifmt(av_find_input_format("avfoundation"));
    require(d!=NULL,"registered input");
    AVFormatContext *s=avformat_alloc_context();s->iformat=&d->p;
    s->priv_data=av_mallocz(d->priv_data_size);
    *(const AVClass **)s->priv_data=d->p.priv_class;
    avf_test_open(s);
    return s;
}
static void finish(AVFormatContext *s)
{
    ffifmt(s->iformat)->read_close(s);avformat_free_context(s);
}

static CMSampleBufferRef blocked(const uint8_t *data,size_t bytes)
{
    CMBlockBufferRef block=NULL;
    require(CMBlockBufferCreateWithMemoryBlock(NULL,NULL,bytes,kCFAllocatorDefault,NULL,0,bytes,0,&block)==noErr,"generated CMBlockBuffer");
    require(CMBlockBufferReplaceDataBytes(data,block,0,bytes)==noErr,"fill generated block");
    AudioStreamBasicDescription desc={.mSampleRate=48000,.mFormatID=kAudioFormatLinearPCM,
        .mFormatFlags=kAudioFormatFlagIsPacked|kAudioFormatFlagIsSignedInteger,
        .mBytesPerPacket=2,.mFramesPerPacket=1,.mBytesPerFrame=2,.mChannelsPerFrame=1,.mBitsPerChannel=16};
    CMAudioFormatDescriptionRef fd=NULL;
    require(CMAudioFormatDescriptionCreate(NULL,&desc,0,NULL,0,NULL,NULL,&fd)==noErr,"generated audio format");
    CMSampleTimingInfo timing={CMTimeMake(1,48000),CMTimeMake(3,2),kCMTimeInvalid};
    CMSampleBufferRef result=NULL;
    require(CMSampleBufferCreateReady(NULL,block,fd,1,1,&timing,1,&bytes,&result)==noErr,"generated sample buffer");
    CFRelease(fd);CFRelease(block);
    return result;
}
static AVPacket *read_packet(AVFormatContext *s,int expected)
{
    AVPacket *p=av_packet_alloc();
    int r=ffifmt(s->iformat)->read_packet(s,p);
    if (r!=expected) fprintf(stderr,"read %d expected %d\n",r,expected);
    require(r==expected,"packet read status");
    return p;
}
static void check_audio(int width,int channels,int planar,int initial)
{
    enum { SAMPLES=5 };
    AVFormatContext *s=context();
    const int count=width*channels*SAMPLES;
    uint8_t src[160], expected[160], sentinel[7]={9,7,6,21,13,58,30};
    for(int t=0;t<SAMPLES;t++) for(int c=0;c<channels;c++) for(int k=0;k<width;k++) {
        int n=(t*channels+c)*width+k;
        expected[n]=(17+n*53)&255;
        src[planar ? (c*SAMPLES+t)*width+k : n]=expected[n];
    }
    avf_test_audio(s,planar,width,channels,initial);
    CMSampleBufferRef audio=blocked(src,count), video=blocked(sentinel,sizeof(sentinel));
    avf_test_frame(s,audio,1);avf_test_frame(s,video,0);
    AVPacket *p=read_packet(s,0);
    require(p->stream_index==3 && p->pts==1500000 && p->dts==p->pts && (p->flags&AV_PKT_FLAG_KEY) &&
            p->size==sizeof(sentinel) && !memcmp(p->data,sentinel,sizeof(sentinel)),"video priority and framed bytes");
    av_packet_free(&p);
    p=read_packet(s,0);
    require(p->stream_index==7 && p->pts==1500000 && p->dts==p->pts && (p->flags&AV_PKT_FLAG_KEY) &&
            p->size==count && !memcmp(p->data,expected,count),"audio timing and interleaving");
    av_packet_free(&p);
    p=read_packet(s,AVERROR(EAGAIN));av_packet_free(&p);
    avf_test_quit(s);
    p=read_packet(s,AVERROR_EOF);av_packet_free(&p);
    CFRelease(audio);CFRelease(video);finish(s);
    printf("video precedence, audio bytes %d channels %d width %d planar %d\n",count,channels,width,planar);
}
static CMSampleBufferRef image(void)
{
    enum { W=5,H=3 };
    CVPixelBufferRef pixel=NULL;
    require(CVPixelBufferCreate(NULL,W,H,kCVPixelFormatType_32BGRA,NULL,&pixel)==kCVReturnSuccess,
            "generated pixel surface");
    require(CVPixelBufferLockBaseAddress(pixel,0)==kCVReturnSuccess,"fill synthetic pixel surface");
    uint8_t *data=CVPixelBufferGetBaseAddress(pixel);size_t pitch=CVPixelBufferGetBytesPerRow(pixel);
    for (int y=0;y<H;y++) {
        memset(data+y*pitch,0xa7,pitch);
        for(int x=0;x<W*4;x++) data[y*pitch+x]=y*20+x;
    }
    CVPixelBufferUnlockBaseAddress(pixel,0);
    CMVideoFormatDescriptionRef f=NULL;
    require(CMVideoFormatDescriptionCreateForImageBuffer(NULL,pixel,&f)==noErr,"generated BGRA format");
    CMSampleTimingInfo timing={CMTimeMake(1,25),CMTimeMake(17,10),kCMTimeInvalid};
    CMSampleBufferRef sample=NULL;
    require(CMSampleBufferCreateReadyWithImageBuffer(NULL,pixel,f,&timing,&sample)==noErr,"generated image sample");
    CFRelease(f);CVPixelBufferRelease(pixel);
    return sample;
}
static void checked_extra(void)
{
    AVFormatContext *s=context();
    CMSampleBufferRef sample=image();
    avf_test_frame(s,sample,0);CFRelease(sample);
    AVPacket *p=read_packet(s,0);
    require(p->size==60 && p->pts==1700000 && p->stream_index==3,"only initialized raw BGRA bytes published");
    for(int i=0;i<60;i++) require(p->data[i]==i,"visible pixels without row padding");
    av_packet_free(&p);
    uint8_t short_data[5]={0};
    sample=blocked(short_data,5);avf_test_audio(s,1,3,2,2);avf_test_frame(s,sample,1);CFRelease(sample);
    p=read_packet(s,AVERROR(EIO));require(!p->size,"malformed audio packet released");av_packet_free(&p);
    p=read_packet(s,AVERROR(EAGAIN));av_packet_free(&p);
    sample=blocked(short_data,5);CFIndex before=CFGetRetainCount(sample);
    avf_test_frame(s,sample,1);finish(s);
    require(CFGetRetainCount(sample)==before,"unread audio sample released at close");
    CFRelease(sample);
    puts("raw image padding, malformed audio and unread-frame close verified");
}
int main(int argc,char **argv)
{
    @autoreleasepool {
        if(argc!=2)return 2;
        avdevice_register_all();
        if(!strcmp(argv[1],"paired")) { check_audio(2,2,0,0);check_audio(2,2,1,80);check_audio(4,2,1,80); }
        else { check_audio(3,3,1,2); check_audio(8,2,1,1); checked_extra(); }
    }
    return 0;
}
