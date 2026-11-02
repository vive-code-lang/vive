/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

enum { PITCH = 256, CAP = 2048, MARK = 0xa5 };
typedef struct State {
    const char *mode;
    AVBufferRef *store;
    int calls, attached, released;
} State;
typedef struct Lease {
    State *state;
    AVBufferRef *owner;
} Lease;

static int is(const State *s, const char *name) { return !strcmp(s->mode, name); }

static void return_view(void *opaque, uint8_t *data)
{
    Lease *view = opaque;
    view->state->released++;
    av_buffer_unref(&view->owner);
    av_free(view);
}

static AVBufferRef *view(State *s, AVBufferRef *owner, size_t extent, int readonly)
{
    Lease *lease = av_mallocz(sizeof(*lease));
    if (!lease || !(lease->owner = av_buffer_ref(owner))) {
        av_free(lease);
        return NULL;
    }
    lease->state = s;
    AVBufferRef *result = av_buffer_create(owner->data, extent, return_view, lease,
                                          readonly ? AV_BUFFER_FLAG_READONLY : 0);
    if (result)
        s->attached++;
    else {
        av_buffer_unref(&lease->owner);
        av_free(lease);
    }
    return result;
}

static int allocate_frame(AVCodecContext *ctx, AVFrame *f, int flags)
{
    State *s = ctx->opaque;
    s->calls++;
    if (is(s,"enomem"))
        return AVERROR(ENOMEM);
    if (is(s,"default")) {
        int ret = avcodec_default_get_buffer2(ctx,f,flags);
        if (ret < 0)
            return ret;
        for (int i = 0; i < AV_NUM_DATA_POINTERS && f->buf[i]; i++) {
            AVBufferRef *owner = f->buf[i];
            AVBufferRef *wrapped = view(s,owner,owner->size,0);
            if (!wrapped)
                return AVERROR(ENOMEM);
            f->buf[i] = wrapped;
            av_buffer_unref(&owner);
        }
        return 0;
    }
    const int planes = f->format == AV_PIX_FMT_UYVY422 ? 1 : 3;
    for (int i = 0; i < planes; i++) {
        if (is(s,"separate")) {
            AVBufferRef *owner = av_buffer_alloc(CAP);
            if (!owner)
                return AVERROR(ENOMEM);
            memset(owner->data,MARK,CAP);
            f->buf[i] = view(s,owner,CAP,0);
            av_buffer_unref(&owner);
            if (!f->buf[i])
                return AVERROR(ENOMEM);
            f->data[i] = f->buf[i]->data + PITCH;
            f->linesize[i] = PITCH;
            continue;
        }
        int offset = PITCH + i * 32 + is(s,"misaligned");
        if (is(s,"plane-overlap") && i == 2)
            offset -= 32;
        f->data[i] = s->store->data + offset;
        f->linesize[i] = PITCH;
        if (is(s,"negative")) {
            f->data[i] += PITCH * (ctx->height - 1);
            f->linesize[i] = -PITCH;
        }
    }
    if (is(s,"separate"))
        return 0;
    size_t extent = is(s,"short-view") ? PITCH + 128 : s->store->size;
    if (is(s,"extended")) {
        f->buf[0] = view(s,s->store,PITCH+1,0);
        f->extended_buf = av_calloc(1,sizeof(*f->extended_buf));
        if (!f->buf[0] || !f->extended_buf || !(f->extended_buf[0] = view(s,s->store,extent,0)))
            return AVERROR(ENOMEM);
        f->nb_extended_buf = 1;
        return 0;
    }
    f->buf[0] = view(s,s->store,is(s,"prefix") ? PITCH+1 : extent,is(s,"readonly"));
    if (!f->buf[0])
        return AVERROR(ENOMEM);
    if (is(s,"prefix") && !(f->buf[1] = view(s,s->store,extent,0)))
        return AVERROR(ENOMEM);
    return 0;
}

static void unmap_guard(void *opaque, uint8_t *data)
{
    munmap(opaque, 2 * (size_t)sysconf(_SC_PAGESIZE));
}

int main(int argc, char **argv)
{
    if (argc != 7)
        return 2;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    State state = { .mode = argv[5] };
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    if (!codec || !ctx || !packet || !frame || !(state.store = av_buffer_alloc(CAP)))
        return 2;
    memset(state.store->data, MARK, CAP);
    ctx->width = atoi(argv[2]); ctx->height = atoi(argv[3]); ctx->thread_count = 1;
    ctx->opaque = &state; ctx->get_buffer2 = allocate_frame;
    FILE *file = fopen(argv[4],"rb");
    if (!file || fseek(file,0,SEEK_END))
        return 2;
    int len = ftell(file);
    rewind(file);
    int slot = is(&state,"input-active") ? PITCH : (is(&state,"input-padding") || is(&state,"borrowed-padding")) ? PITCH + 192 : PITCH + 128;
    int shares = is(&state,"input-active") || is(&state,"input-gap") || is(&state,"input-padding") || is(&state,"borrowed-padding");
    if (shares) {
        if (!is(&state,"borrowed-padding") && !(packet->buf = av_buffer_ref(state.store)))
            return 2;
        packet->data = state.store->data + slot;
        packet->size = len;
    } else if (is(&state,"overdeclared")) {
        size_t page = sysconf(_SC_PAGESIZE);
        uint8_t *p = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED || mprotect(p + page, page, PROT_NONE))
            return 2;
        packet->data = p + page - 16;
        packet->buf = av_buffer_create(packet->data,16,unmap_guard,p,0);
        packet->size = len;
    } else if (av_new_packet(packet,len) < 0) {
        return 2;
    }
    int stored = is(&state,"overdeclared") ? 16 : len;
    if (fread(packet->data,1,stored,file) != stored)
        return 2;
    fclose(file);
    if (shares)
        memset(packet->data+len,0,AV_INPUT_BUFFER_PADDING_SIZE);
    uint8_t before[CAP];
    memcpy(before,state.store->data,CAP);
    int ret = avcodec_open2(ctx,codec,NULL), got = 0;
    int opened = ret;
    int direct = !strcmp(argv[6],"direct");
    if (ret >= 0 && direct) {
        ret = ffcodec(codec)->cb.decode(ctx,frame,&got,packet);
    } else if (ret >= 0) {
        ret = avcodec_send_packet(ctx,packet);
        if (ret >= 0) ret = avcodec_receive_frame(ctx,frame);
        got = ret >= 0;
    }
    av_packet_free(&packet);
    if (got && !(held = av_frame_clone(frame)))
        return 2;
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    const int live = state.attached - state.released;
    const int changed = memcmp(before,state.store->data,CAP) != 0;
    const int packet_changed = shares ? !!memcmp(before+slot,state.store->data+slot,len) : 0;
    const int padding_changed = shares ? !!memcmp(before+slot+len,state.store->data+slot+len,AV_INPUT_BUFFER_PADDING_SIZE) : 0;
    av_buffer_unref(&state.store);
    if (held) {
        int bytes = av_image_get_buffer_size(held->format,held->width,held->height,1);
        uint8_t *raw = av_malloc(bytes);
        if (live <= 0 || !raw || av_image_copy_to_buffer(raw,bytes,(const uint8_t *const *)held->data,
            held->linesize,held->format,held->width,held->height,1) != bytes || fwrite(raw,1,bytes,stdout) != bytes)
            return 2;
        av_free(raw);
        av_frame_free(&held);
    }
    fprintf(stderr,"receipt open=%d ret=%d got=%d calls=%d live=%d attached=%d released=%d changed=%d packet=%d padding=%d\n",
            opened,ret,got,state.calls,live,state.attached,state.released,changed,packet_changed,padding_changed);
    return state.attached == state.released ? 0 : 2;
}
