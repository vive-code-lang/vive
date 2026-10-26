/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "avi.h"
#include <errno.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static void packet_json(const struct AviPacket *p,bool raw)
{
    printf("{\"stream_index\":%u,\"dts\":%"PRIu64,p->stream,p->dts);
    if (!raw) printf(",\"pts\":%"PRIu64",\"duration\":%"PRIu64,p->dts,p->duration);
    printf(",\"size\":\"%"PRIu64"\",\"pos\":\"%"PRIu64"\",\"flags\":\"%s\"}",
           p->size,p->pos,p->key ? "K__" : "___");
}

static bool number(const char *s,uint64_t *v)
{
    char *end; errno=0;
    unsigned long long n=strtoull(s,&end,10);
    if (!*s || *s<'0' || *s>'9' || *end || errno) return false;
    *v=n; return true;
}

int main(int argc,char **argv)
{
    bool seek=argc==5 && (!strcmp(argv[1],"--seek") || !strcmp(argv[1],"--seek-info") || !strcmp(argv[1],"--seek-us"));
    bool index=argc==3 && !strcmp(argv[1],"--index");
    bool raw=argc==3 && !strcmp(argv[1],"--probe-raw");
    if (!raw && !index && !seek && !(argc==3 && !strcmp(argv[1],"--probe"))) return vive_avi_command(argc,argv);
    const char *src=argv[argc-1];
    FILE *f=!strcmp(src,"-") || !strcmp(src,"pipe:0") ? stdin : fopen(src,"rb");
    if (!f) return 1;
    struct AviFile m={0};
    const char *err=seek || index ? avi_load_index(f,&m) : avi_read(f,&m,NULL,NULL,NULL);
    if (!err && seek) {
        uint64_t st=0,ts=0;
        const struct AviPacket *p=NULL;
        if (number(argv[2],&st) && number(argv[3],&ts) && st<AVI_TRACKS)
            p=!strcmp(argv[1],"--seek-us") ? avi_seek_us(f,&m,(unsigned)st,ts) : avi_seek(f,&m,(unsigned)st,ts);
        if (!p) err="no indexed seek target";
        else if (!strcmp(argv[1],"--seek-info")) { packet_json(p,false); puts(""); }
        else {
            uint8_t buffer[8192];
            for (uint64_t n=p->size; n && !err;) {
                size_t k=n<sizeof buffer ? (size_t)n : sizeof buffer;
                if (fread(buffer,1,k,f)!=k || fwrite(buffer,1,k,stdout)!=k) err="cannot read indexed packet";
                n-=k;
            }
        }
    } else if (!err) {
        printf("{\"streams\":[");
        for (size_t i=0;i<m.streams;++i) {
            const struct AviTrack *s=&m.track[i];
            if (i) putchar(',');
            printf("{\"index\":%zu,\"time_base\":\"%"PRIu64"/%"PRIu64"\"",i,s->scale,s->rate);
            if (s->kind==AVI_VIDEO) {
                printf(",\"codec_name\":\"%s\",\"width\":%"PRIu64",\"height\":%"PRIu64,
                       s->codec==0x46465631 ? "ffv1" : s->codec==0x4d4a5047 ? "mjpeg" : "rawvideo",s->width,s->height);
                if (s->extra) printf(",\"extradata_size\":%"PRIu64,s->extra);
            }
            else printf(",\"codec_name\":\"pcm_%s\",\"channels\":%"PRIu64",\"sample_rate\":\"%"PRIu64"\",\"bits_per_sample\":%"PRIu64,
                        s->depth==8 ? "u8" : s->depth==16 ? "s16le" : s->depth==24 ? "s24le" : "s32le",s->channels,s->hz,s->depth);
            putchar('}');
        }
        printf("],\"packets\":[");
        bool comma=false;
        for (size_t i=0;i<m.packets;++i) if (m.packet[i].size) {
            if (comma) putchar(',');
            packet_json(&m.packet[i],raw); comma=true;
        }
        printf("],\"index\":{\"segments\":%zu,\"idx1_entries\":%zu,\"masters\":%zu,\"leaves\":%zu,\"payload_bytes_read\":%"PRIu64"}}\n",m.segments,m.idx1,m.masters,m.leaves,m.payload_bytes_read);
    }
    if (f!=stdin) fclose(f);
    avi_clear(&m);
    if (err) fprintf(stderr,"AVI: %s\n",err);
    return err!=NULL;
}
