#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavcodec/bsf.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"

typedef struct {
    const AVClass *class;
    AVBSFContext *bsf;
    AVRational framerate;
    uint32_t temporal, frame;
    int64_t pos;
} ObservedContext;

typedef struct {
    uint8_t *data;
    int total, position, chunk, fault_at, fault, fired, allocations, fail_allocation;
    int last_growth_failed;
} Input;
static Input *active;
#ifdef TRACE_CHECKED
#include "value-results/vive_av1_annexb_packet_header.h"
static unsigned calls, ready, invalid, fragment, octets;
struct vive_av1_annexb_packet_header_result __real_vive_av1_annexb_packet_header(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
struct vive_av1_annexb_packet_header_result __wrap_vive_av1_annexb_packet_header(const uint8_t *p,size_t n,uint64_t phase,uint64_t groups,uint64_t value,uint64_t t,uint64_t f) {
    struct vive_av1_annexb_packet_header_result r=__real_vive_av1_annexb_packet_header(p,n,phase,groups,value,t,f);
    calls++; ready+=r.out_next_phase==3; invalid+=r.out_next_phase==4; fragment+=r.out_next_phase<3; octets+=(unsigned)r.out_used;
    return r;
}
#endif

static void packet_bytes(const AVPacket *pkt) {
    for (int i = 0; i < pkt->size; ++i) printf("%02x", pkt->data[i]);
}
static int read_input(void *opaque, uint8_t *dst, int room) {
    Input *in = opaque;
    int n;
    if (in->fault && !in->fired && in->position == in->fault_at) {
        in->fired++;
        n = in->fault == 1 ? AVERROR(EIO) : in->fault == 2 ? AVERROR(EAGAIN) :
            in->fault == 3 ? AVERROR_EOF : 0;
    } else if (in->position >= in->total) {
        n = AVERROR_EOF;
    } else {
        n = FFMIN(FFMIN(room, in->chunk), in->total - in->position);
        if (in->fault && !in->fired && in->position < in->fault_at)
            n = FFMIN(n, in->fault_at - in->position);
        memcpy(dst, in->data + in->position, n);
        in->position += n;
    }
    printf("IO %d %d %d\n", room, n, in->position);
    return n;
}
int __real_av_grow_packet(AVPacket *, int);
int __wrap_av_grow_packet(AVPacket *pkt, int size) {
    int fail = active && ++active->allocations == active->fail_allocation;
    if (fail) av_max_alloc(1);
    int ret = __real_av_grow_packet(pkt, size);
    if (fail) {
        av_max_alloc(INT32_MAX);
        active->last_growth_failed = ret;
        printf("ALLOC %d %d %d\n", active->allocations, size, ret);
    }
    return ret;
}
int __real_av_get_packet(AVIOContext *, AVPacket *, int);
int __wrap_av_get_packet(AVIOContext *pb, AVPacket *pkt, int size) {
    int64_t at = avio_tell(pb);
    int ret = __real_av_get_packet(pb, pkt, size);
    printf("GET %d %" PRId64 " %d %" PRId64 " %d %d\n",
           size, at, ret, avio_tell(pb), pkt->size, pkt->flags);
    return ret;
}

static void snapshot(AVFormatContext *s, Input *io) {
    ObservedContext state;
    memcpy(&state, s->priv_data, sizeof state);
    printf("STATE %u %u %" PRId64 " %" PRId64 " %d %d %d\n", state.temporal, state.frame,
           state.pos, avio_tell(s->pb), io->position, s->pb->eof_reached, s->pb->error);
}
static int sample(const char *id, const char *filename, int api, int chunk, int buffer, int fault_at, int fault, int fail_alloc, int limit) {
    FILE *f = fopen(filename, "rb");
    if (!f) return 2;
    fseek(f, 0, SEEK_END); int bytes = (int)ftell(f); rewind(f);
    Input io = {.total=bytes, .chunk=chunk, .fault_at=fault_at, .fault=fault, .fail_allocation=fail_alloc};
    io.data = av_malloc(bytes + AV_INPUT_BUFFER_PADDING_SIZE + 1);
    if (!io.data || fread(io.data, 1, bytes, f) != (size_t)bytes) return 2;
    fclose(f);
    memset(io.data + bytes, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    AVIOContext *pb = avio_alloc_context(av_malloc(buffer), buffer, 0, &io, read_input, NULL, NULL);
    AVFormatContext *s = avformat_alloc_context();
    const AVInputFormat *format = av_find_input_format("av1");
    const FFInputFormat *demux = ffifmt(format);
    AVPacket *pkt = av_packet_alloc();
    if (!pb || !s || !format || !pkt) return 2;
    s->pb = pb; s->flags |= AVFMT_FLAG_CUSTOM_IO;
    if (fault == 4) pb->max_packet_size = buffer;
    active = &io;
#ifdef TRACE_CHECKED
    calls=ready=invalid=fragment=octets=0;
#endif
    printf("CASE %s %d %d %d %d %d %d\n", id, api, chunk, buffer, fault_at, fault, fail_alloc);
    int rc;
    if (api == 0) {
        s->iformat = format;
        s->priv_data = av_mallocz(demux->priv_data_size);
        if (!s->priv_data) return 2;
        *(const AVClass **)s->priv_data = format->priv_class;
        av_opt_set_defaults(s->priv_data);
        rc = demux->read_header(s);
    } else {
        rc = avformat_open_input(&s, NULL, format, NULL);
    }
    printf("OPEN %d\n", rc);
    int successes=0, bad=0;
    if (rc >= 0) {
        for (int i=0; i<limit && bad<4; ++i) {
            int64_t before = avio_tell(pb);
            rc = api == 0 ? demux->read_packet(s, pkt) : av_read_frame(s,pkt);
            printf("READ %d %d %d %d %" PRId64 " %" PRId64 " %" PRId64 " ", i, rc, pkt->size, pkt->flags, pkt->pos, pkt->pts, pkt->dts);
            packet_bytes(pkt); puts("");
            snapshot(s,&io);
            if (rc >= 0) { successes++; bad=0; }
            else if (before == avio_tell(pb)) bad++; else bad=0;
            av_packet_unref(pkt);
        }
    }
    printf("END %d %d %d %d %d\n", successes, io.allocations, io.fired, io.last_growth_failed, io.position);
#ifdef TRACE_CHECKED
    fprintf(stderr,"CHECKED %s %u %u %u %u %u\n",id,calls,ready,invalid,fragment,octets);
#endif
    active = NULL; av_packet_free(&pkt);
    if (s) avformat_close_input(&s);
    av_freep(&pb->buffer); avio_context_free(&pb); av_free(io.data);
    return 0;
}
int main(int argc,char **argv) {
    if (argc!=3) return 2;
    FILE *manifest=fopen(argv[1],"r"); if(!manifest)return 2;
    av_log_set_level(AV_LOG_QUIET);
    char id[180],base[180],path[4096];int api,chunk,buffer,at,fault,alloc,limit;
    while (fscanf(manifest,"%179s %179s %d%d%d%d%d%d%d",id,base,&api,&chunk,&buffer,&at,&fault,&alloc,&limit)==9) {
        snprintf(path,sizeof path,"%s/%s",argv[2],base);
        if(sample(id,path,api,chunk,buffer,at,fault,alloc,limit))return 2;
    }
    return fclose(manifest)!=0;
}
