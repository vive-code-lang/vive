/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Every V4L2 open goes to this memory device. */
#include "config.h"
#include "libavdevice/v4l2-common.h"
#include "libavdevice/avdevice.h"
#include "libavformat/demux.h"
#include "libavutil/opt.h"
#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { FD = 3049, BUFFERS = 3, FRAME = 4*3*3, SPAN = 64 };
enum fault { OK, ONE_BUFFER, PLANES, SMALL, MMAP_ERROR, QUERY_ERROR, Q_ERROR, ON_ERROR };
enum event { FRAME_OK, INTERRUPTED, WOULD_BLOCK, CORRUPT_FRAME, SHORT_FRAME, BAD_INDEX };
static enum fault fault;
static enum event event;
static unsigned multi, queued, dq_index, enqueues, mapped, unmapped, opened, closed, streamon;
static int mapped_plane[BUFFERS];
static uint8_t buffers[BUFFERS][SPAN];
static enum v4l2_buf_type type(void) { return multi ? V4L2_BUF_TYPE_VIDEO_CAPTURE_MPLANE : V4L2_BUF_TYPE_VIDEO_CAPTURE; }
static void require(int ok, const char *what)
{
    if (!ok) { fprintf(stderr, "V4L2 capture fixture failed: %s\n", what); exit(1); }
}
static int refuse(int error) { errno=error; return -1; }
int __wrap_open(const char *path, int flags, ...)
{
    require(!strcmp(path, "synthetic-capture") && (flags & O_ACCMODE) == O_RDWR, "private capture endpoint");
    opened++;
    return FD;
}
int __wrap_open64(const char *path, int flags, ...) { return __wrap_open(path,flags); }
int __real_close(int);
int __wrap_close(int fd)
{
    if (fd != FD) return __real_close(fd);
    closed++;
    return 0;
}

int __wrap_ioctl(int fd, unsigned long request, ...)
{
    require(fd == FD, "capture ioctl");
    va_list args; va_start(args,request); void *arg=va_arg(args, void *); va_end(args);
    switch (request) {
    case VIDIOC_QUERYCAP: {
        struct v4l2_capability *p=arg;
        memset(p, 0, sizeof(*p));
        p->capabilities=V4L2_CAP_STREAMING | (multi ? V4L2_CAP_VIDEO_CAPTURE_MPLANE : V4L2_CAP_VIDEO_CAPTURE);
        memcpy(p->card,"synthetic",10);
        return 0;
    }
    case VIDIOC_G_INPUT: *(int*)arg=1; return 0;
    case VIDIOC_S_INPUT: return 0;
    case VIDIOC_ENUMINPUT: {
        struct v4l2_input *p=arg;
        memcpy(p->name,"channel",8); p->std=0;
        return 0;
    }
    case VIDIOC_G_FMT: case VIDIOC_S_FMT: {
        struct v4l2_format *f=arg;
        require(f->type==type(), "capture format type");
        if (request==VIDIOC_S_FMT && f->fmt.pix.pixelformat!=V4L2_PIX_FMT_RGB24) return refuse(EINVAL);
        f->fmt.pix.width=4; f->fmt.pix.height=3; f->fmt.pix.pixelformat=V4L2_PIX_FMT_RGB24;
        return 0;
    }
    case VIDIOC_G_STD: return refuse(ENOTTY);
    case VIDIOC_G_PARM: {
        struct v4l2_streamparm *p=arg;
        p->parm.capture.timeperframe.numerator=1; p->parm.capture.timeperframe.denominator=25; return 0;
    }
    case VIDIOC_REQBUFS: {
        struct v4l2_requestbuffers *p=arg;
        require(p->type==type() && p->memory==V4L2_MEMORY_MMAP,"mapping request");
        p->count=fault==ONE_BUFFER ? 1 : BUFFERS;
        return 0;
    }
    case VIDIOC_QUERYBUF: {
        struct v4l2_buffer *b=arg;
        if (fault==QUERY_ERROR && b->index==1) return refuse(EIO);
        require(b->index<BUFFERS && b->type==type(),"query index");
        unsigned length=fault==SMALL && b->index==1 ? 3 : SPAN;
        if (multi) {
            require(b->m.planes && b->length>=1,"multiplanar request");
            b->m.planes[0].length=length; b->m.planes[0].m.mem_offset=b->index*4096;
            b->length=fault==PLANES && b->index==1 ? 2 : 1;
        } else { b->length=length; b->m.offset=b->index*4096; }
        return 0;
    }
    case VIDIOC_QBUF: {
        struct v4l2_buffer *b=arg;
        if (fault==Q_ERROR && b->index==1) return refuse(EIO);
        require(opened!=closed && b->index<BUFFERS && !(queued & (1u<<b->index)),"queue one live driver buffer");
        queued |= 1u<<b->index; enqueues++;
        return 0;
    }
    case VIDIOC_STREAMON:
        if (fault==ON_ERROR) return refuse(EBUSY);
        require(queued==7,"all buffers ready before stream-on"); streamon++; return 0;
    case VIDIOC_STREAMOFF:
        require(streamon!=0,"stream-off after stream-on"); streamon--; return 0;
    case VIDIOC_DQBUF: {
        struct v4l2_buffer *b=arg;
        if (event==INTERRUPTED) { event=FRAME_OK; return refuse(EINTR); }
        if (event==WOULD_BLOCK) return refuse(EAGAIN);
        if (event==BAD_INDEX) { b->index=BUFFERS+7; return 0; }
        unsigned i=dq_index;
        require(streamon && (queued & (1u<<i)),"dequeue an active buffer");
        queued &= ~(1u<<i); b->index=i;
        if (event==CORRUPT_FRAME) b->flags=V4L2_BUF_FLAG_ERROR;
        unsigned n=event==SHORT_FRAME ? FRAME-1 : FRAME;
        if (multi) { b->length=1; b->m.planes[0].bytesused=n; } else b->bytesused=n;
        b->timestamp.tv_sec=13; b->timestamp.tv_usec=17+i;
        return 0;
    }
    default: fprintf(stderr,"unhandled ioctl %lx\n",request); abort();
    }
}

void *__real_mmap(void *, size_t, int, int, int, off_t);
void *__wrap_mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off)
{
    if (fd!=FD) return __real_mmap(addr,len,prot,flags,fd,off);
    unsigned i=off/4096;
    require(i<BUFFERS && !mapped_plane[i] && len==SPAN,"synthetic capture mapping");
    if (fault==MMAP_ERROR && i==1) { errno=ENOMEM; return MAP_FAILED; }
    mapped_plane[i]=1; mapped++;
    for (unsigned j=0;j<SPAN;j++) buffers[i][j]=i*53+j*3;
    return buffers[i];
}
void *__wrap_mmap64(void *p,size_t n,int prot,int flags,int f,int64_t off) { return __wrap_mmap(p,n,prot,flags,f,off); }
int __real_munmap(void *, size_t);
int __wrap_munmap(void *addr, size_t n)
{
    for (unsigned i=0;i<BUFFERS;i++) if (addr==buffers[i]) {
        require(n==SPAN && mapped_plane[i],"unmap one live capture mapping");
        mapped_plane[i]=0;
        memset(buffers[i],0xda,SPAN);
        unmapped++;
        return 0;
    }
    return __real_munmap(addr,n);
}

static AVFormatContext *device(void)
{
    AVFormatContext *ctx=avformat_alloc_context();
    const FFInputFormat *d=ffifmt(av_find_input_format("video4linux2"));
    ctx->iformat=&d->p;
    ctx->url=av_strdup("synthetic-capture");
    ctx->priv_data=av_mallocz(d->priv_data_size);
    *(const AVClass **)ctx->priv_data=d->p.priv_class;
    av_opt_set_defaults(ctx->priv_data);
    av_opt_set(ctx->priv_data,"pixel_format","rgb24",0);
    ctx->flags |= AVFMT_FLAG_NONBLOCK;
    queued=dq_index=0;
    return ctx;
}

static AVPacket *read_frame(AVFormatContext *ctx,unsigned index,enum event e,int expected)
{
    AVPacket *pkt=av_packet_alloc();
    dq_index=index; event=e;
    int ret=ffifmt(ctx->iformat)->read_packet(ctx,pkt);
    require(ret==expected,"capture status");
    if (ret>=0) {
        require(pkt->pts==13000017+index && pkt->size==ret,"timestamp and payload size");
        if (ret) require(!memcmp(pkt->data,buffers[index],ret),"generated bytes");
    }
    return pkt;
}

static void capture(int mplane,int retain)
{
    multi=mplane;
    AVFormatContext *ctx=device();
    const FFInputFormat *d=ffifmt(ctx->iformat);
    require(d->read_header(ctx)==0,"capture header");
    AVStream *st=ctx->streams[0];
    require(st->codecpar->format==AV_PIX_FMT_RGB24 && st->codecpar->width==4 &&
            st->codecpar->height==3 && st->avg_frame_rate.num==25,"published stream");
    AVPacket *loan=read_frame(ctx,0,INTERRUPTED,FRAME);
    require(loan->data==buffers[0],"zero-copy frame");
    AVPacket *copy=read_frame(ctx,1,FRAME_OK,FRAME);
    require(copy->data!=buffers[1] && (queued & 2),"low queue uses copied frame");
    av_packet_free(&copy);
    int before=enqueues;
    if (retain) {
        d->read_close(ctx);
        avformat_free_context(ctx);
        require(mapped!=unmapped && loan->data[0]==0 && loan->data[8]==24,"mapping outlives device");
        av_packet_free(&loan);
        require(before==enqueues,"detached packet does not queue a closed descriptor");
    } else {
        av_packet_free(&loan);
        require(enqueues==before+1,"release requeues borrowed frame");
        AVPacket *empty=read_frame(ctx,2,CORRUPT_FRAME,0);
        av_packet_free(&empty);
        empty=read_frame(ctx,2,SHORT_FRAME,0);
        av_packet_free(&empty);
        empty=read_frame(ctx,0,WOULD_BLOCK,AVERROR(EAGAIN));
        av_packet_free(&empty);
        empty=read_frame(ctx,0,BAD_INDEX,AVERROR(EINVAL));
        av_packet_free(&empty);
        d->read_close(ctx);
        avformat_free_context(ctx);
    }
    require(opened==closed && mapped==unmapped && !streamon,"capture lifetime");
    printf("capture planes %d retained %d, mapped/copied frames and cleanup\n",mplane,retain);
}

static void fail_setup(enum fault f,int expected)
{
    multi=1; fault=f;
    AVFormatContext *ctx=device();
    require(ffifmt(ctx->iformat)->read_header(ctx)==expected,"failed setup status");
    avformat_free_context(ctx);
    require(mapped==unmapped && opened==closed,"partial setup releases mappings and descriptor");
    printf("fault %d result %d\n",f,expected);
    fault=OK;
}

int main(int argc,char **argv)
{
    if (argc!=2) return 2;
    avdevice_register_all();
    if (!strcmp(argv[1],"paired")) {
        capture(0,0); capture(1,0);
    } else {
        capture(0,1); capture(1,1);
        fail_setup(ONE_BUFFER,AVERROR(ENOMEM));
        fail_setup(PLANES,AVERROR_PATCHWELCOME);
        fail_setup(SMALL,AVERROR(ENOMEM));
        fail_setup(MMAP_ERROR,AVERROR(ENOMEM));
        fail_setup(QUERY_ERROR,AVERROR(EIO));
        fail_setup(Q_ERROR,AVERROR(EIO));
        fail_setup(ON_ERROR,AVERROR(EBUSY));
    }
    return 0;
}
