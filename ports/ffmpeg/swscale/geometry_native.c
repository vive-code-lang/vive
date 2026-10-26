/* Exercise the public resize ABI on genuine libavutil frames, including owner refusal. */
#define _POSIX_C_SOURCE 200809L
#include "resize.h"
#include <inttypes.h>
#include <stdio.h>
#include <time.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"

static const char *const formats[] = {
    "monow","monob","gray","gray16be","rgb24","rgb48be","rgba","ya8","ya16be"
};
static const int flags[] = {SWS_POINT, SWS_BILINEAR, SWS_BICUBIC};
static size_t attempts, refuse_at, live;

#ifdef GEOMETRY_COMPARE
extern bool vive_sws_original(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif

void *geometry_calloc(size_t n, size_t size)
{
    if (++attempts == refuse_at) return NULL;
    void *p = calloc(n, size);
    live += p != NULL;
    return p;
}

void geometry_free(void *p)
{
    if (p) --live;
    free(p);
}

static AVFrame *frame(int fmt, int w, int h)
{
    AVFrame *f = av_frame_alloc();
    if (!f) return NULL;
    f->format = av_get_pix_fmt(formats[fmt]);
    f->width = w;
    f->height = h;
    if (av_frame_get_buffer(f, 32) < 0) {
        av_frame_free(&f);
        return NULL;
    }
    return f;
}

static bool file_rows(AVFrame *f, const char *name, size_t row, bool read)
{
    FILE *in = fopen(name, "rb");
    if (!in) return false;
    uint8_t *data = malloc(row);
    bool ok = data != NULL;
    for (int y = 0; ok && y < f->height; ++y) {
        uint8_t *p = f->data[0] + (size_t)f->linesize[0]*y;
        ok = fread(data, 1, row, in) == row;
        if (ok && read) memcpy(p, data, row);
        if (ok && !read) ok = memcmp(p, data, row) == 0;
    }
    ok = ok && fgetc(in) == EOF;
    free(data);
    fclose(in);
    return ok;
}

static bool sentinel(const AVFrame *f, size_t active)
{
    for (int y = 0; y < f->height; ++y)
        for (size_t x = active; x < (size_t)f->linesize[0]; ++x)
            if (f->data[0][(size_t)y*f->linesize[0]+x] != 0xb3) return false;
    return true;
}

static bool fresh_frame(AVFrame *dst, const AVFrame *src, int mode)
{
    SwsContext *ctx=sws_alloc_context();
    if (!ctx) return false;
    ctx->threads=1;
    ctx->flags=flags[mode];
    bool ok=sws_scale_frame(ctx,dst,src)>=0;
    sws_free_context(&ctx);
    return ok;
}

static uint64_t clock_ns(void)
{
    struct timespec stamp;
    clock_gettime(CLOCK_MONOTONIC,&stamp);
    return (uint64_t)stamp.tv_sec*1000000000+stamp.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 9 && argc != 11) return 2;
    int fmt=atoi(argv[1]), mode=atoi(argv[2]);
    int sw=atoi(argv[3]), sh=atoi(argv[4]), dw=atoi(argv[5]), dh=atoi(argv[6]);
    AVFrame *src=frame(fmt,sw,sh), *stock=frame(fmt,dw,dh), *vive=frame(fmt,dw,dh);
    AVFrame *fresh=argc==11 ? frame(fmt,dw,dh) : NULL;
#ifdef GEOMETRY_COMPARE
    AVFrame *control=frame(fmt,dw,dh);
#endif
    SwsContext *ctx=sws_alloc_context();
    int rc=1;
    uint64_t sr,dr;
    if (!src || !stock || !vive || !ctx || !vive_sws_row_bytes(fmt,sw,&sr) ||
        !vive_sws_row_bytes(fmt,dw,&dr) || !file_rows(src,argv[7],sr,true)) goto done;
    ctx->threads=1;
    ctx->flags=flags[mode];
    if (sws_scale_frame(ctx,stock,src)<0 || !file_rows(stock,argv[8],dr,false)) goto done;
    size_t ss=src->linesize[0], ds=vive->linesize[0], ns=ss*(sh-1)+sr, nd=ds*(dh-1)+dr;
    memset(vive->data[0],0xb3,ds*dh);
    uint64_t written=91;
    if (!vive_sws_resize(src->data[0],ns,vive->data[0],nd,fmt,mode,sw,sh,dw,dh,ss,ds,&written) ||
        written!=nd || live || !file_rows(vive,argv[8],dr,false) || !sentinel(vive,dr)) goto done;
    size_t allocations=attempts;
    for (size_t n=1; n<=allocations; ++n) {
        refuse_at=n;
        attempts=0;
        written=91;
        memset(vive->data[0],0xb3,ds*dh);
        if (vive_sws_resize(src->data[0],ns,vive->data[0],nd,fmt,mode,sw,sh,dw,dh,ss,ds,&written) ||
            attempts!=n || live || written!=91 || !sentinel(vive,0)) goto done;
    }
    if (argc==11) {
#ifdef GEOMETRY_COMPARE
        static const int order[4][4]={{0,1,3,2},{1,2,0,3},{2,3,1,0},{3,0,2,1}};
        static const char *const labels[4]={"stock_reused","stock_fresh","vive","original"};
        if (!control) goto done;
        memset(control->data[0],0xb3,ds*dh);
        if (!vive_sws_original(src->data[0],ns,control->data[0],nd,fmt,mode,sw,sh,dw,dh,ss,ds,&written) ||
            written!=nd || !file_rows(control,argv[8],dr,false) || !sentinel(control,dr)) goto done;
#else
        static const int order[6][3]={{0,1,2},{1,2,0},{2,0,1},{2,1,0},{1,0,2},{0,2,1}};
        static const char *const labels[3]={"stock_reused","stock_fresh","vive"};
#endif
        int arms=(int)(sizeof(order[0])/sizeof(order[0][0]));
        int orders=(int)(sizeof(order)/sizeof(order[0]));
        int repeats=atoi(argv[9]), blocks=atoi(argv[10]);
        if (!fresh || !fresh_frame(fresh,src,mode) || !file_rows(fresh,argv[8],dr,false)) goto done;
        for (int block=0;block<blocks;++block) {
            for (int position=0;position<arms;++position) {
                int arm=order[block%orders][position];
                uint64_t start=clock_ns();
                for (int i=0;i<repeats;++i) {
                    if (arm==0 && sws_scale_frame(ctx,stock,src)<0) goto done;
                    if (arm==1 && !fresh_frame(fresh,src,mode)) goto done;
                    if (arm==2 && (!vive_sws_resize(src->data[0],ns,vive->data[0],nd,fmt,mode,sw,sh,dw,dh,
                                                    ss,ds,&written) || written!=nd)) goto done;
#ifdef GEOMETRY_COMPARE
                    if (arm==3 && (!vive_sws_original(src->data[0],ns,control->data[0],nd,fmt,mode,sw,sh,dw,dh,
                                                      ss,ds,&written) || written!=nd)) goto done;
#endif
                }
                printf("%d\t%d\t%s\t%d\t%" PRIu64 "\n",block,position,labels[arm],repeats,clock_ns()-start);
            }
        }
        if (!file_rows(stock,argv[8],dr,false) || !file_rows(fresh,argv[8],dr,false) ||
            !file_rows(vive,argv[8],dr,false) || !sentinel(vive,dr)) goto done;
#ifdef GEOMETRY_COMPARE
        if (!file_rows(control,argv[8],dr,false) || !sentinel(control,dr)) goto done;
#endif
    } else {
        printf("%zu\n",allocations);
    }
    rc=0;
done:
#ifdef GEOMETRY_COMPARE
    av_frame_free(&control);
#endif
    av_frame_free(&fresh);
    av_frame_free(&src);
    av_frame_free(&stock);
    av_frame_free(&vive);
    sws_free_context(&ctx);
    return rc;
}
