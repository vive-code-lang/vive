#include "libavcodec/bsf.h"
#include "libavcodec/packet.h"
#include "libavutil/error.h"
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>

static void packet(AVBSFContext *bsf, int n, int suffix, int index)
{
    AVPacket *source = av_packet_alloc();
    AVPacket *sent = av_packet_alloc();
    AVPacket *out = av_packet_alloc();
    assert(source && sent && out && av_new_packet(source, n) == 0);
    memset(source->data, 0x71, n);
    memset(source->data + n - suffix, 0, suffix);
    source->pts = 1000 + index;
    source->dts = 900 + index;
    assert(av_packet_ref(sent, source) == 0 && av_bsf_send_packet(bsf, sent) == 0);
    assert(av_bsf_receive_packet(bsf, out) == 0);
    assert(out->size == n-suffix && out->pts == 1000+index && out->dts == 900+index);
    assert(out->data == source->data && !memcmp(out->data,source->data,out->size));
    assert(source->size == n && av_bsf_receive_packet(bsf, sent) == AVERROR(EAGAIN));
    av_packet_free(&out); av_packet_free(&sent); av_packet_free(&source);
}
int main(void)
{
    AVBSFContext *bsf = NULL;
    assert(av_bsf_alloc(av_bsf_get_by_name("chomp"), &bsf) == 0);
    bsf->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    bsf->par_in->codec_id = AV_CODEC_ID_MPEG2VIDEO;
    assert(av_bsf_init(bsf) == 0);
    const int lengths[] = {1,2,3,16,127,4097,32768};
    int index=0;
    for (unsigned i=0; i<sizeof(lengths)/sizeof(*lengths); ++i) {
        int n=lengths[i];
        packet(bsf,n,0,index++); packet(bsf,n,1,index++);
        packet(bsf,n,n/2,index++); packet(bsf,n,n,index++);
    }
    AVPacket *out=av_packet_alloc();
    assert(av_bsf_send_packet(bsf,NULL)==0);
    assert(av_bsf_receive_packet(bsf,out)==AVERROR_EOF);
    av_bsf_flush(bsf);
    packet(bsf,17,9,index++);
    av_packet_free(&out); av_bsf_free(&bsf);
    printf("chomp: %d ref-counted packets, retained PTS/DTS, EOF, flush and reuse\n",index);
}
