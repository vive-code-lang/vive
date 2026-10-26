/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "webp.h"
#include "output.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

struct Bytes { uint8_t *data; size_t size; };

static bool read_input(const char *path,struct Bytes *input)
{
    FILE *file=!strcmp(path,"-") ? stdin : fopen(path,"rb");
    if(!file) return false;
    uint8_t block[32768];
    size_t n, room=0;
    bool ok=true;
    while((n=fread(block,1,sizeof block,file))!=0) {
        if(n>SIZE_MAX-input->size) {ok=false; break;}
        size_t needed=input->size+n;
        if(needed>room) {
            room=room<=SIZE_MAX/2 && 2*room>=needed ? 2*room : needed;
            uint8_t *larger=realloc(input->data,room);
            if(!larger) {ok=false; break;}
            input->data=larger;
        }
        memcpy(input->data+input->size,block,n);
        input->size=needed;
    }
    ok=ok && !ferror(file);
    if(file!=stdin && fclose(file)) ok=false;
    return ok;
}

static bool dimension(const char *arg,uint64_t *value)
{
    if(*arg<'1' || *arg>'9') return false;
    char *end;
    errno=0;
    *value=strtoull(arg,&end,10);
    return !errno && !*end && *value<=16384;
}

static bool aliases(const char *source,const char *output)
{
    struct stat a,b;
    if(!source || !strcmp(source,"-") || !strcmp(output,"-")) return false;
    return !stat(source,&a) && !stat(output,&b) && a.st_dev==b.st_dev && a.st_ino==b.st_ino;
}

static bool write_output(const char *path,const uint8_t *data,size_t size)
{
    FILE *file=!strcmp(path,"-") ? stdout : fopen(path,"wb");
    if(!file) return false;
    bool ok=fwrite(data,1,size,file)==size;
    return fclose(file)==0 && ok;
}

static bool decode(const char *input,const char *output,bool argb)
{
    struct Bytes src={0};
    uint64_t w,h,alpha,offset,n,written;
    bool ok=!aliases(input,output) && read_input(input,&src) &&
            vive_webp_info(src.data,src.size,&w,&h,&alpha,&offset,&n);
    size_t bytes=ok ? (size_t)(w*h*4) : 0;
    uint8_t *rgba=ok ? malloc(bytes) : NULL;
    ok=ok && rgba && (argb ? webp_decode_argb : webp_decode_rgba)(src.data,src.size,rgba,bytes,&written) &&
       write_output(output,rgba,(size_t)written);
    free(rgba);free(src.data);
    return ok;
}

static bool encode(const char *input,const char *output,const char *table,uint64_t width,uint64_t height)
{
    struct Bytes src={0}, palette={0};
    uint64_t bound, colors, alpha, written;
    bool ok=!aliases(input,output) && !aliases(table,output) && read_input(input,&src) && (!table || (read_input(table,&palette) && palette.size)) &&
            vive_webp_plan(src.data,src.size,palette.data,palette.size,width,height,&bound,&colors,&alpha) &&
            bound<=SIZE_MAX;
    uint8_t *encoded=ok ? malloc((size_t)bound) : NULL;
    ok=ok && encoded && vive_webp_encode(src.data,src.size,palette.data,palette.size,encoded,(size_t)bound,width,height,&written);
    if(ok) ok=write_output(output,encoded,(size_t)written);
    free(encoded); free(palette.data); free(src.data);
    return ok;
}

static bool encode_ffmpeg(const char *input,const char *output,const char *format,uint64_t width,uint64_t height)
{
    struct Bytes raw={0};
    uint64_t layout,bound,n;
    bool ok=!aliases(input,output) && webp_output_layout(format,&layout) && read_input(input,&raw) &&
            vive_webp_output_plan(raw.size,width,height,layout,&bound);
    uint8_t *encoded=ok ? malloc((size_t)bound) : NULL;
    ok=ok && encoded && webp_encode_ffmpeg(raw.data,raw.size,encoded,(size_t)bound,width,height,layout,&n) &&
       write_output(output,encoded,(size_t)n);
    free(encoded);free(raw.data);
    return ok;
}

static bool inspect(const char *path)
{
    struct Bytes src={0};
    uint64_t w,h,alpha,offset,n;
    bool ok=read_input(path,&src) && vive_webp_info(src.data,src.size,&w,&h,&alpha,&offset,&n);
    if(ok) ok=printf("{\"width\":%"PRIu64",\"height\":%"PRIu64",\"alpha_hint\":%"PRIu64
                     ",\"payload\":%"PRIu64",\"size\":%"PRIu64"}\n",w,h,alpha,offset,n)>0 && fflush(stdout)==0;
    free(src.data);
    return ok;
}

int main(int argc,char **argv)
{
    bool ok;
    uint64_t width,height;
    if(argc==3 && !strcmp(argv[1],"info")) ok=inspect(argv[2]);
    else if(argc==4 && (!strcmp(argv[1],"decode") || !strcmp(argv[1],"decode-argb")))
        ok=decode(argv[2],argv[3],!strcmp(argv[1],"decode-argb"));
    else if(argc==7 && !strcmp(argv[1],"encode-ffmpeg") && dimension(argv[2],&width) && dimension(argv[3],&height))
        ok=encode_ffmpeg(argv[5],argv[6],argv[4],width,height);
    else if((argc==6 || argc==7) && !strcmp(argv[1],"encode") &&
            dimension(argv[2],&width) && dimension(argv[3],&height))
        ok=encode(argv[4],argv[5],argc==7 ? argv[6] : NULL,width,height);
    else {
        fputs("usage: vive-webp encode WIDTH HEIGHT INPUT OUTPUT [RGBA_PALETTE]\n"
              "       vive-webp encode-ffmpeg WIDTH HEIGHT RAW_FORMAT INPUT OUTPUT\n"
              "       vive-webp decode|decode-argb INPUT OUTPUT\n"
              "       vive-webp info INPUT\n",stderr);
        return 2;
    }
    if(!ok) fputs("invalid lossless WebP input or I/O failure\n",stderr);
    return ok ? 0 : 1;
}
