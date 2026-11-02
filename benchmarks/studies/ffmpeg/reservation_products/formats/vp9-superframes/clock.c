/* Time the actual registered libavcodec send/receive path on real VP9 packets. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/log.h"

static uint64_t now(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) exit(2);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static int u32(FILE *f)
{
    uint8_t s[4];
    if (fread(s,1,4,f)!=4) exit(2);
    return s[0] | s[1]<<8 | s[2]<<16 | (unsigned)s[3]<<24;
}

int main(int argc, char **argv)
{
    if (argc!=4) return 2;
    FILE *f=fopen(argv[2],"rb");
    if (!f) return 2;
    int n=u32(f), rotations=atoi(argv[3]);
    AVPacket **packets=calloc(n,sizeof(*packets));
    AVPacket *in=av_packet_alloc(), *out=av_packet_alloc();
    AVBSFContext *ctx=NULL;
    if (!packets||!in||!out||av_bsf_alloc(av_bsf_get_by_name(argv[1]),&ctx)<0) return 2;
    av_log_set_level(AV_LOG_QUIET);
    ctx->par_in->codec_type=AVMEDIA_TYPE_VIDEO;ctx->par_in->codec_id=AV_CODEC_ID_VP9;
    ctx->time_base_in=(AVRational){1,1000};
    if (av_bsf_init(ctx)<0) return 2;
    for (int i=0;i<n;i++) {
        int size=u32(f);packets[i]=av_packet_alloc();
        if (!packets[i]||av_new_packet(packets[i],size)<0||fread(packets[i]->data,1,size,f)!=(size_t)size) return 2;
        packets[i]->pts=packets[i]->dts=i*33;packets[i]->duration=33;
    }
    fclose(f);
    uint64_t started=0, emitted=0, bytes=0, sum=0;
    for (int repetition=0;repetition<=rotations;repetition++) {
        if (repetition==1) {started=now();emitted=bytes=sum=0;}
        for (int i=0; i<n; ++i) {
            if (av_packet_ref(in,packets[i])<0 || av_bsf_send_packet(ctx,in)<0) return 3;
            int rc;
            while ((rc=av_bsf_receive_packet(ctx,out))==0) {
#ifdef VIVE_RECORD_PACKETS
                if (repetition == 1) record_packet(out);
#endif
                emitted++;bytes+=out->size;
                if (out->size) sum+=out->data[0]+out->data[out->size-1];
                av_packet_unref(out);
            }
            if (rc!=AVERROR(EAGAIN)) return 3;
        }
        av_bsf_flush(ctx);
    }
    uint64_t elapsed=now()-started;
#ifdef VIVE_RECORD_PACKETS
    elapsed = 0;
#endif
    printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",
           elapsed,(uint64_t)n*rotations,emitted,bytes,sum);
    for(int i=0;i<n;i++)av_packet_free(&packets[i]);
    free(packets);av_packet_free(&in);av_packet_free(&out);av_bsf_free(&ctx);
}
