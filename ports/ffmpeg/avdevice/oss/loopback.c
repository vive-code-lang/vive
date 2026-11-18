/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Linker-wrapped OSS endpoint. Every platform call is handled in memory. */
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/soundcard.h>
#include <unistd.h>
#include "libavutil/opt.h"
#include "libavdevice/avdevice.h"
#include "libavformat/demux.h"
#include "libavformat/mux.h"

enum { TEST_FD = 912, BLOCK = 4096 };
static int formats, legacy, opened, closed, nonblock, stereo, selected, speed;
static int mode, read_result, writes;
static uint8_t wire[BLOCK*3];
static size_t wire_size;

int __wrap_avpriv_open(const char *path, int flags, ...)
{
    if (strcmp(path, "test-oss")) abort();
    opened++; return TEST_FD;
}
int __wrap_fcntl(int fd, int request, ...)
{
    if (fd != TEST_FD || request != F_SETFL) abort();
    nonblock++; return 0;
}
int __wrap_fcntl64(int fd, int request, ...)
{
    return __wrap_fcntl(fd, request);
}
int __real_close(int);
int __wrap_close(int fd)
{
    if (fd != TEST_FD) return __real_close(fd);
    closed++; return 0;
}
int __wrap_ioctl(int fd, unsigned long request, ...)
{
    if (fd != TEST_FD) abort();
    va_list args; va_start(args, request); void *value=va_arg(args, void *); va_end(args);
    if (request == SNDCTL_DSP_GETFMTS) {
        if (legacy) { errno=ENOTTY; return -1; }
        *(int*)value=formats;
    } else if (request == SNDCTL_DSP_SETFMT) selected=*(int*)value;
    else if (request == SNDCTL_DSP_STEREO) stereo=*(int*)value;
    else if (request == SNDCTL_DSP_SPEED) { speed=*(int*)value; *(int*)value=44100; }
    else if (request == SNDCTL_DSP_GETISPACE) ((audio_buf_info*)value)->bytes=128;
    else abort();
    return 0;
}
ssize_t __real_read(int,void *,size_t);
ssize_t __wrap_read(int fd, void *dst, size_t length)
{
    if (fd!=TEST_FD) return __real_read(fd,dst,length);
    if (read_result<0) { errno=EAGAIN;return -1; }
    for (int i=0; i<read_result; i++) ((uint8_t*)dst)[i]=i+1;
    return read_result;
}
ssize_t __real_write(int,const void *,size_t);
ssize_t __wrap_write(int fd,const void *src,size_t length)
{
    if (fd!=TEST_FD) return __real_write(fd,src,length);
    writes++;
    if (mode==1 && writes<=2) { errno=writes==1?EINTR:EAGAIN;return -1; }
    if (mode==2 && writes==1) length=5;
    if (mode==3) return 0;
    if (mode==4) { errno=EPIPE;return -1; }
    if (wire_size+length>sizeof(wire)) abort();
    memcpy(wire+wire_size,src,length);wire_size+=length;return length;
}
int64_t __wrap_av_gettime(void) { return 123456789; }

static int input_case(int supported,int old)
{
    const FFInputFormat *d=ffifmt(av_find_input_format("oss"));
    AVFormatContext *s=avformat_alloc_context();s->iformat=&d->p;s->url=av_strdup("test-oss");
    s->priv_data=av_mallocz(d->priv_data_size); *(const AVClass**)s->priv_data=d->p.priv_class;av_opt_set_defaults(s->priv_data);
    formats=supported; legacy=old; selected=nonblock=stereo=speed=0;
    int ret=d->read_header(s);
    printf("open %d selected %d nonblock %d stereo %d rate %d\n",ret,selected,nonblock,stereo,speed);
    if (!ret) {
        AVStream *st=s->streams[0]; printf("stream %s %d %d\n",avcodec_get_name(st->codecpar->codec_id),st->codecpar->sample_rate,st->codecpar->ch_layout.nb_channels);
        for (int i=0;i<3;i++) {
            AVPacket *pkt=av_packet_alloc();read_result=i==0?17:i==1?0:-1;ret=d->read_packet(s,pkt);
            printf("read %d size %d pts %"PRId64" ",ret,pkt->size,pkt->pts);
            for(int j=0;j<pkt->size;j++) printf("%02x",pkt->data[j]);
            putchar('\n');av_packet_free(&pkt);
        }
        d->read_close(s);
    }
    avformat_free_context(s);return opened==closed;
}

static int output_case(int scenario)
{
    AVFormatContext *s=NULL; if (avformat_alloc_output_context2(&s,NULL,"oss","test-oss")<0)return 0;
    const FFOutputFormat *d=ffofmt(s->oformat);AVStream *st=avformat_new_stream(s,NULL);
    st->codecpar->sample_rate=48000;st->codecpar->ch_layout.nb_channels=2;
    formats=AFMT_S16_LE | AFMT_S16_BE;legacy=0;mode=scenario;writes=0;wire_size=0;
    int ret=d->write_header(s);uint8_t data[BLOCK+12];
    for (size_t i=0;i<sizeof(data);i++)data[i]=(uint8_t)(i*17+23);
    AVPacket p={.data=data,.size=31};
    if (!ret)ret=d->write_packet(s,&p);
    p.data=data+31;p.size=sizeof(data)-31;
    if (!ret)ret=d->write_packet(s,&p);
    d->write_trailer(s);
    printf("output %d ret %d writes %d bytes %zu matched %d\n",scenario,ret,writes,wire_size,
           wire_size==BLOCK && memcmp(wire,data,BLOCK)==0);
    avformat_free_context(s);return opened==closed;
}
int main(int argc,char **argv)
{
    avdevice_register_all();
    setenv("AUDIO_FLIP_LEFT","1",1);
    if(argc!=2)return 2;
    if(!strcmp(argv[1],"legacy"))return !input_case(0,1);
    if(!strcmp(argv[1],"eintr"))return !output_case(1);
    if(!strcmp(argv[1],"partial"))return !output_case(2);
    if(!strcmp(argv[1],"zero"))return !output_case(3);
    if(!strcmp(argv[1],"fatal"))return !output_case(4);
    return !(input_case(AFMT_S16_LE|AFMT_S16_BE,0) && input_case(AFMT_S16_BE,0) && input_case(0,0) && output_case(0));
}
