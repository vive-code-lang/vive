/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/bsf.h"
#include "libavcodec/codec_desc.h"
#include "libavformat/avformat.h"
#include "libavcodec/av1_parse.h"
#include "libavutil/intreadwrite.h"

/* Each file records the exact public packet sequence in one representation. */
typedef struct Outputs {
    FILE *properties, *payload, *side, *elementary;
    unsigned packets;
    int prepend;
    enum AVCodecID codec;
} Outputs;

static void put_u32(FILE *file, uint32_t value)
{
    uint8_t data[4];
    AV_WB32(data,value);
    fwrite(data,1,sizeof(data),file);
}

static void emit(Outputs *out, const AVPacket *p)
{
    fprintf(out->properties,"%u\t%d\t%"PRId64"\t%"PRId64"\t%"PRId64"\t%"PRId64"\t%d\t%d\t%d\t%d/%d\n",
            out->packets++,p->size,p->pts,p->dts,p->duration,p->pos,p->flags,p->stream_index,
            p->side_data_elems,p->time_base.num,p->time_base.den);
    size_t leading = 0;
    if (out->prepend && out->codec == AV_CODEC_ID_AV1 &&
        av_packet_get_side_data(p,AV_PKT_DATA_NEW_EXTRADATA,NULL)) {
        AV1OBU first;
        /* A temporal delimiter stays first when rebuilding an elementary AV1 temporal unit. */
        if (ff_av1_extract_obu(&first,p->data,p->size,NULL)>0 && first.type==AV1_OBU_TEMPORAL_DELIMITER) {
            leading=first.raw_size;
            fwrite(p->data,1,leading,out->elementary);
        }
    }
    put_u32(out->side,p->side_data_elems);
    for (int i=0; i<p->side_data_elems; ++i) {
        const AVPacketSideData *s=&p->side_data[i];
        put_u32(out->side,s->type);
        put_u32(out->side,s->size);
        fwrite(s->data,1,s->size,out->side);
        if (out->prepend && s->type==AV_PKT_DATA_NEW_EXTRADATA)
            fwrite(s->data,1,s->size,out->elementary);
    }
    fwrite(p->data,1,p->size,out->payload);
    if (p->size>leading) fwrite(p->data+leading,1,p->size-leading,out->elementary);
}

static int transfer(AVBSFContext *filter, AVPacket *in, AVPacket *packet, Outputs *out)
{
    int ret=av_bsf_send_packet(filter,in);
    if (ret<0) return ret;
    while ((ret=av_bsf_receive_packet(filter,packet))>=0) {
        emit(out,packet);
        av_packet_unref(packet);
    }
    return ret==AVERROR(EAGAIN) || ret==AVERROR_EOF ? 0 : ret;
}

/* stdin can carry the exact NALs from V-Nova's original LCEVCbin reader. */
static int read_record(AVPacket *pkt)
{
    uint8_t head[20];
    size_t n=fread(head,1,sizeof(head),stdin);
    if (!n && feof(stdin)) return AVERROR_EOF;
    if (n!=sizeof(head)) return AVERROR_INVALIDDATA;
    int ret=av_new_packet(pkt,AV_RB32(head));
    if (ret<0) return ret;
    pkt->pts=(int64_t)AV_RB64(head+4);
    pkt->dts=(int64_t)AV_RB64(head+12);
    return fread(pkt->data,1,pkt->size,stdin)==(size_t)pkt->size ? 0 : AVERROR_INVALIDDATA;
}

int main(int argc,char **argv)
{
    if (argc!=8) return 2;
    AVFormatContext *format=NULL;
    AVBSFContext *bsf=NULL;
    AVPacket *in=av_packet_alloc(), *packet=av_packet_alloc();
    Outputs out={fopen(argv[4],"wb"),fopen(argv[5],"wb"),fopen(argv[6],"wb"),fopen(argv[7],"wb"),0,atoi(argv[3])};
    int ret=av_bsf_list_parse_str(argv[2],&bsf), video=0;
    if (ret<0 || !in || !packet || !out.properties || !out.payload || !out.side || !out.elementary) return 2;
    if (!strcmp(argv[1],"-")) {
        bsf->par_in->codec_type=AVMEDIA_TYPE_VIDEO;
        bsf->par_in->codec_id=AV_CODEC_ID_LCEVC;
        bsf->time_base_in=(AVRational){1,90000};
    } else {
        if ((ret=avformat_open_input(&format,argv[1],NULL,NULL))<0 ||
            (ret=avformat_find_stream_info(format,NULL))<0 ||
            (ret=av_find_best_stream(format,AVMEDIA_TYPE_VIDEO,-1,-1,NULL,0))<0) goto done;
        video=ret;
        if ((ret=avcodec_parameters_copy(bsf->par_in,format->streams[video]->codecpar))<0) goto done;
        bsf->time_base_in=format->streams[video]->time_base;
    }
    out.codec=bsf->par_in->codec_id;
    if ((ret=av_bsf_init(bsf))<0) goto done;
    while ((ret=format ? av_read_frame(format,in):read_record(in))>=0) {
        if (in->stream_index==video && (ret=transfer(bsf,in,packet,&out))<0) goto done;
        av_packet_unref(in);
    }
    if (ret==AVERROR_EOF) ret=transfer(bsf,NULL,packet,&out);
done:
    fprintf(out.properties,"return\t%d\n",ret);
    fclose(out.properties);fclose(out.payload);fclose(out.side);fclose(out.elementary);
    av_packet_free(&in);av_packet_free(&packet);av_bsf_free(&bsf);avformat_close_input(&format);
    return ret<0 ? 1 : 0;
}
