#include "libavcodec/bsf.h"
#include "libavcodec/packet.h"
#include "valgrind/callgrind.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    AVBSFContext *ctx;
    assert(argc == 2 && av_bsf_alloc(av_bsf_get_by_name("chomp"), &ctx) == 0);
    ctx->par_in->codec_id = AV_CODEC_ID_MPEG2VIDEO;
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    assert(av_bsf_init(ctx) == 0);
    FILE *f = fopen(argv[1], "rb");
    assert(f && !fseek(f, 0, SEEK_END));
    int n = ftell(f);
    rewind(f);
    AVPacket *original = av_packet_alloc(), *in = av_packet_alloc(), *out = av_packet_alloc();
    assert(original && in && out && av_new_packet(original, n) == 0);
    assert(fread(original->data, 1, n, f) == (size_t)n); fclose(f);
    int kept = n;
    while (kept && !original->data[kept-1]) --kept;
    for (int i=0; i<33; ++i) {
        assert(av_packet_ref(in, original) == 0 && av_bsf_send_packet(ctx, in) == 0);
        if (i) CALLGRIND_TOGGLE_COLLECT;
        int rc = av_bsf_receive_packet(ctx, out);
        if (i) CALLGRIND_TOGGLE_COLLECT;
        assert(rc == 0 && out->size == kept && memcmp(out->data, original->data, kept)==0);
        av_packet_unref(out);
    }
    printf("%d bytes, 32 measured calls\n", n);
    av_packet_free(&original); av_packet_free(&in); av_packet_free(&out); av_bsf_free(&ctx);
}
