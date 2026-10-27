/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
 * Test-only libwebp control. The Vive application never links this file. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <webp/decode.h>
#include <webp/encode.h>

static int picture(int argc,char **argv)
{
    if(argc!=10) return 2;
    int w=atoi(argv[2]),h=atoi(argv[3]);
    size_t size=(size_t)w*h*4;
    uint8_t *raw=malloc(size);
    WebPConfig cfg;WebPPicture pic;WebPMemoryWriter writer;
    if(!raw || fread(raw,1,size,stdin)!=size || !WebPConfigInit(&cfg) || !WebPPictureInit(&pic)) return 1;
    cfg.quality=(float)atoi(argv[4]);cfg.method=atoi(argv[5]);cfg.partitions=atoi(argv[6]);
    cfg.filter_type=atoi(argv[7]);cfg.filter_strength=atoi(argv[8]);cfg.segments=atoi(argv[9]);
    pic.width=w;pic.height=h;pic.use_argb=1;WebPMemoryWriterInit(&writer);
    pic.writer=WebPMemoryWrite;pic.custom_ptr=&writer;
    int ok=WebPPictureImportRGBA(&pic,raw,w*4) && WebPEncode(&cfg,&pic) && fwrite(writer.mem,1,writer.size,stdout)==writer.size;
    free(raw);WebPPictureFree(&pic);WebPMemoryWriterClear(&writer);
    return !ok;
}

static int yuv(void)
{
    size_t size=0,cap=65536;uint8_t *data=malloc(cap);size_t n;
    if(!data) return 1;
    while((n=fread(data+size,1,cap-size,stdin))) {
        size+=n;
        if(size==cap) {cap*=2;uint8_t *more=realloc(data,cap);if(!more){free(data);return 1;}data=more;}
    }
    WebPDecoderConfig cfg;
    if(!WebPInitDecoderConfig(&cfg) || WebPGetFeatures(data,size,&cfg.input)!=VP8_STATUS_OK) {free(data);return 1;}
    int alpha=cfg.input.has_alpha;
    cfg.output.colorspace=alpha ? MODE_YUVA : MODE_YUV;
    int ok=WebPDecode(data,size,&cfg)==VP8_STATUS_OK;
    if(ok) {
        const WebPYUVABuffer *p=&cfg.output.u.YUVA;
        const uint8_t *planes[]={p->y,p->u,p->v,p->a};
        int stride[]={p->y_stride,p->u_stride,p->v_stride,p->a_stride};
        for(int i=0;i<3+alpha && ok;i++) {
            int subsampled=i==1 || i==2;
            size_t w=subsampled ? (size_t)(cfg.input.width+1)/2 : (size_t)cfg.input.width;
            int h=subsampled ? (cfg.input.height+1)/2 : cfg.input.height;
            for(int y=0;y<h;y++) if(fwrite(planes[i]+y*stride[i],1,w,stdout)!=w) {ok=0;break;}
        }
    }
    free(data);WebPFreeDecBuffer(&cfg.output);
    return !ok;
}

int main(int argc,char **argv)
{
    if(argc==2 && !strcmp(argv[1],"yuv")) return yuv();
    if(argc>=2 && !strcmp(argv[1],"encode")) return picture(argc,argv);
    return 2;
}
