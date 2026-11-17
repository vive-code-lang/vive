/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/internal.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

static const uint8_t wave[] = {
    'R','I','F','F',36,0,0,0,'W','A','V','E','f','m','t',' ',16,0,0,0,
    1,0,1,0,0x44,0xac,0,0,0x88,0x58,1,0,2,0,16,0,'d','a','t','a',0,0,0,0
};

static const char *iname(const AVInputFormat *f) { return f ? f->name : "-"; }
static const char *oname(const AVOutputFormat *f) { return f ? f->name : "-"; }

struct Feed { const uint8_t *data; int size, at, chunk, fault, reads; };

static int read_packet(void *opaque, uint8_t *dst, int count)
{
    struct Feed *f = opaque;
    if (f->fault >= 0 && f->at >= f->fault) return AVERROR(EIO);
    if (f->at == f->size) return AVERROR_EOF;
    if (count > f->chunk) count = f->chunk;
    if (count > f->size - f->at) count = f->size - f->at;
    memcpy(dst, f->data + f->at, count);
    f->at += count;
    ++f->reads;
    return count;
}

static int buffered(const uint8_t *data, int size, int chunk, int fault, int offset, int max, int known)
{
    struct Feed feed = {data, size, 0, chunk, fault, 0};
    uint8_t *buffer = av_malloc(128);
    AVIOContext *io = avio_alloc_context(buffer, 128, 0, &feed, read_packet, NULL, NULL);
    if (!io) return 1;
    const AVInputFormat *format = known ? av_find_input_format("wav") : NULL;
    int rc = av_probe_input_buffer2(io, &format, "p.unknown", NULL, offset, max);
    int64_t pos = avio_tell(io);
    uint8_t head[11];
    int count = avio_read(io, head, sizeof(head));
    printf("io %d %d %d %d %d %d %d %lld %d %s ",size,chunk,fault,offset,max,known,rc,(long long)pos,feed.reads,iname(format));
    printf("%d ",count);
    for (int i=0; i<count; ++i) printf("%02x",head[i]);
    putchar('\n');
    av_freep(&io->buffer);
    avio_context_free(&io);
    return 0;
}

int main(void)
{
    setvbuf(stdout, NULL, _IONBF, 0);
    av_log_set_level(AV_LOG_QUIET);
    const char *file[] = {NULL,"","p.wav","a.b.WAV","p.jpg","frame-%03d.png","p.mkv","x.unknown","http://x/y.aac?c=7"};
    const char *key[] = {NULL,"","wav","matroska","gif","ssegment","segment","mpeg","image2","bogus"};
    const char *mime[] = {NULL,"audio/wav","audio/mpeg","video/webm","application/octet-stream"};
    for (unsigned a=0; a<sizeof(key)/sizeof(*key); ++a)
        for (unsigned b=0; b<sizeof(file)/sizeof(*file); ++b)
            for (unsigned c=0; c<sizeof(mime)/sizeof(*mime); ++c) {
                const AVOutputFormat *f=av_guess_format(key[a],file[b],mime[c]);
                printf("fmt %u %u %u %s",a,b,c,oname(f));
                if (f && file[b]) for (int t=0; t<5; ++t) printf(" %d",av_guess_codec(f,key[a],file[b],mime[c],t));
                putchar('\n');
            }
    for (unsigned f=0; f<sizeof(file)/sizeof(*file); ++f)
        printf("ext %u %d %d\n",f,av_match_ext(file[f],"aac,wav"),ff_match_url_ext(file[f],"aac,wav"));
    char longurl[164];
    strcpy(longurl,"http://server/a.");
    memset(longurl+16,'a',sizeof(longurl)-17);
    longurl[sizeof(longurl)-1]=0;
    for (int len=127; len<=132; ++len) {
        char saved=longurl[15+len];longurl[15+len]=0;
        printf("long %d %d\n",len,ff_match_url_ext(longurl,"none"));longurl[15+len]=saved;
    }
    uint8_t bytes[8192 + AVPROBE_PADDING_SIZE] = {0};
    const int sizes[] = {0,9,10,11,26,27,50,256,2048};
    for (int pattern=0; pattern<8; ++pattern) {
        memset(bytes,0,sizeof(bytes));
        if (pattern==0) memcpy(bytes,wave,sizeof(wave));
        if (pattern>=1 && pattern<=5) {
            memcpy(bytes,"ID3\4\0\0\0\0\0\0",10);
            if (pattern==2) bytes[9]=110;
            if (pattern==3) bytes[6]=0x7f;
            if (pattern==4) bytes[6]=0x80;
            if (pattern==5) { memcpy(bytes+10,bytes,10); memcpy(bytes+20,wave,sizeof(wave)); }
            else memcpy(bytes+10,wave,sizeof(wave));
        }
        if (pattern==6) memcpy(bytes,"OggS",4);
        if (pattern==7) memcpy(bytes,"\x1a\x45\xdf\xa3",4);
        uint8_t padded[sizeof(bytes)];
        for (unsigned n=0;n<sizeof(sizes)/sizeof(*sizes);++n) {
            memcpy(padded, bytes, sizes[n]);
            memset(padded + sizes[n], 0, AVPROBE_PADDING_SIZE);
            const char *filename = file[(pattern+n) % (sizeof(file)/sizeof(*file))];
            for (unsigned k=0;k<sizeof(mime)/sizeof(*mime);++k)
                for (int opened=0;opened<2;++opened) {
                    AVProbeData pd={filename ? filename : "",padded,sizes[n],mime[k]};
                    int score=-1;
                    const AVInputFormat *f=av_probe_input_format3(&pd,opened,&score);
                    printf("probe %d %d %u %d %s %d",pattern,sizes[n],k,opened,iname(f),score);
                    int cuts[]={-1,0,24,25,49,50,99,100};
                    for (unsigned i=0;i<sizeof(cuts)/sizeof(*cuts);++i) {
                        int floor=cuts[i];f=av_probe_input_format2(&pd,opened,&floor);
                        printf(" %s/%d",iname(f),floor);
                    }
                    putchar('\n');
                }
        }
    }
    for (int at=0;at<=4;at+=4) {
        memset(bytes,0,sizeof(bytes));memcpy(bytes+at,wave,sizeof(wave));
        for (int length=0;length<3;++length) for(int chunk=1;chunk<=256;chunk*=16)
            for(int bad=0;bad<2;++bad) for(int max=0;max<3;++max) for(int known=0;known<2;++known) {
                int sizes[]={9,317,7000}, limits[]={0,2047,4097};
                if(buffered(bytes,sizes[length],chunk,bad?17:-1,at,limits[max],known)) return 1;
            }
    }
    return 0;
}
