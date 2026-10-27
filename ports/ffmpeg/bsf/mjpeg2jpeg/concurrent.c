/* Exercise simultaneous first use and post-close output in independent AVBSF contexts. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/bsf.h"
#include "libavcodec/packet.h"

enum { THREADS = 16, CONTEXTS = 8 };
static pthread_barrier_t start;
static unsigned char *source, *expected;
static int nsource, nexpected;

static void *exercise(void *arg)
{
    pthread_barrier_wait(&start);
    for (int i = 0; i < CONTEXTS; ++i) {
        AVBSFContext *ctx;
        const AVBitStreamFilter *filter = av_bsf_get_by_name("mjpeg2jpeg");
        assert(filter && av_bsf_alloc(filter, &ctx) == 0);
        ctx->par_in->codec_id = AV_CODEC_ID_MJPEG;
        assert(av_bsf_init(ctx) == 0);
        AVPacket *in = av_packet_alloc(), *out = av_packet_alloc();
        assert(in && out && av_new_packet(in, nsource) == 0);
        memcpy(in->data, source, nsource);
        assert(av_bsf_send_packet(ctx, in) == 0 && av_bsf_receive_packet(ctx, out) == 0);
        av_bsf_free(&ctx);
        assert(out->size == nexpected && !memcmp(out->data, expected, nexpected));
        av_packet_free(&in);
        av_packet_free(&out);
    }
    return NULL;
}
static unsigned char *read_file(const char *name, int *length)
{
    FILE *f = fopen(name,"rb");
    assert(f && !fseek(f,0,SEEK_END));
    *length = ftell(f);
    rewind(f);
    unsigned char *p = malloc(*length);
    assert(p && fread(p,1,*length,f) == *length);
    fclose(f);
    return p;
}
int main(int argc,char **argv)
{
    pthread_t threads[THREADS];
    assert(argc == 3);
    source = read_file(argv[1],&nsource);
    expected = read_file(argv[2],&nexpected);
    assert(pthread_barrier_init(&start,NULL,THREADS) == 0);
    for (int i = 0; i < THREADS; i++)
        assert(pthread_create(&threads[i],NULL,exercise,NULL) == 0);
    for (int i = 0; i < THREADS; i++)
        assert(pthread_join(threads[i],NULL) == 0);
    assert(pthread_barrier_destroy(&start) == 0);
    printf("%d simultaneous entrants, %d independent filters and retained outputs, %d bytes each\n",THREADS,THREADS*CONTEXTS,nexpected);
    free(source);
    free(expected);
}
